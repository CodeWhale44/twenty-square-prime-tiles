module

public import Init

@[expose] public section

/- Kernel check of the lower bound of 22. A 5-square connected tile is prime
   because 5 is prime. A 10-square tile only needs tests for areas 2 and 5.
   Every domino covers one square of each color. A split into two congruent
   connected pentominoes must occur among the partitions enumerated below.
   The two separate global censuses supply the upper bound. -/
namespace HamiltonTwenty
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

/-- An integer coordinate for the center of a unit grid square. -/
abbrev Point := Int × Int
/-- A finite list of grid cells. The theorem requires the witnessed board to have distinct cells. -/
abbrev Shape := List Point

/-- True when the two cells share a unit-length edge. -/
def adj (p q : Point) : Bool := (p.1-q.1).natAbs + (p.2-q.2).natAbs == 1
/-- Grow the set reachable from the first cell along shared edges for as many steps as there are cells. Accept exactly when every cell is reached and the shape is nonempty. -/
def conn (s : Shape) : Bool :=
  let seen := (List.replicate s.length ()).foldl (fun visited _ =>
    s.filter (fun p => visited.contains p || visited.any (adj p))) [s.headD (0,0)]
  !s.isEmpty && seen.length == s.length

/-- Translate the list of cells so the minimum coordinates of its bounding box are zero. -/
def norm (s : Shape) : Shape :=
  let start := s.headD (0,0)
  let corner := s.foldl (fun (a : Point) p => (min a.1 p.1, min a.2 p.2)) start
  s.map fun p => (p.1-corner.1, p.2-corner.2)
/-- All eight lattice orientations, normalized by translation, including reflections. -/
def images (s : Shape) : List Shape :=
  let step := fun (state : Shape × List Shape) (_ : Unit) =>
    let r := state.1
    (r.map (fun p => (-p.2,p.1)), norm r :: norm (r.map (fun p => (-p.1,p.2))) :: state.2)
  ((List.replicate 4 ()).foldl step (s, [])).2

/-- For equal-length cell lists, test every square symmetry followed by a translation for set containment. On shapes with distinct cells this is equality up to free congruence. -/
def congr (s t : Shape) : Bool :=
  let b := norm t
  s.length == t.length && (images s).any fun a => a.all fun p => b.contains p

/-- Partition the supplied list into a chosen k-element portion and its complement. -/
def splits : Nat → Shape → List (Shape × Shape)
  | 0, all => [([], all)]
  | _+1, [] => []
  | k+1, x :: xs =>
      ((splits k xs).map fun (a,b) => (x::a,b)) ++
      ((splits (k+1) xs).map fun (a,b) => (a,x::b))

/-- Sum of squared Euclidean distances over unordered pairs in a shape.
Equivalent to k times the sum of squared norms minus the squared norm of the sum.
This quantity is invariant under the square symmetries and translation. -/
def moment (s : Shape) : Int :=
  let sx := s.foldl (fun z p => z + p.1) 0
  let sy := s.foldl (fun z p => z + p.2) 0
  let square := s.foldl (fun z p => z + p.1*p.1 + p.2*p.2) 0
  (Int.ofNat s.length)*square - sx*sx - sy*sy

/-- For a ten-cell list, test every five/five split with the distinguished first cell in the chosen half. Reject the tile if a connected first half is congruent to its complement. -/
def noPentominoPair (s : Shape) : Bool :=
  (splits 4 s.tail!).all fun (a,b) =>
    let first := s.head! :: a
    moment first != moment b || !conn first || !congr first b
/-- A sufficient finite primeness test for this certificate. Accept a connected five-cell piece or a connected ten-cell piece with nonzero checkerboard imbalance and no split into two congruent connected pentominoes. -/
def primeHere (s : Shape) : Bool :=
  let black := s.countP fun p => (p.1 + p.2) % 2 == 0
  conn s && (s.length == 5 || (s.length == 10 && 2*black != 10 && noPentominoPair s))

/-- Test a tiling certificate. Its first tile passes primeHere. Every tile is congruent to that first tile. Flattening gives as many entries as the duplicate-free board and contains every cell of the board, so each board cell occurs exactly once. -/
def validFactor (b : Shape) (t : List Shape) : Bool :=
  let s := t.headD []
  let u := t.flatten
  primeHere s && t.all (congr s) && u.length == b.length &&
    b.all (fun p => u.contains p) && decide b.Nodup
/-- Given each tile with its moment, reject if any pair has equal moment and is congruent. -/
def differentMomentsOrShapes : List (Int × Shape) → Bool
  | [] => true
  | (m,s) :: rest => !(rest.any (fun (n,t) => m == n && congr s t)) &&
      differentMomentsOrShapes rest
/-- Test pairwise incongruence of tile representatives using their squared-distance moments to skip incompatible pairs. -/
def allDifferent (ss : List Shape) : Bool :=
  differentMomentsOrShapes (ss.map (fun s => (moment s, s)))


def board : Shape := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(3,4),(3,5)]

def division0 : List Shape := [[(0,0),(0,1),(0,2),(0,3),(0,4)],[(2,0),(2,1),(2,2),(2,3),(2,4)],[(1,1),(1,2),(1,3),(1,4),(1,5)],[(3,1),(3,2),(3,3),(3,4),(3,5)]]

theorem legal0 : validFactor board division0 = true := by decide +kernel

def division1 : List Shape := [[(0,0),(0,1),(1,1),(0,2),(0,3)],[(2,0),(2,1),(3,1),(2,2),(2,3)],[(1,2),(1,3),(0,4),(1,4),(1,5)],[(3,2),(3,3),(2,4),(3,4),(3,5)]]

theorem legal1 : validFactor board division1 = true := by decide +kernel

def division2 : List Shape := [[(0,0),(0,1),(1,1),(0,2),(1,2)],[(2,0),(2,1),(3,1),(2,2),(3,2)],[(0,3),(1,3),(0,4),(1,4),(1,5)],[(2,3),(3,3),(2,4),(3,4),(3,5)]]

theorem legal2 : validFactor board division2 = true := by decide +kernel

def division3 : List Shape := [[(0,0),(0,1),(1,1),(1,2),(1,3)],[(2,0),(2,1),(3,1),(3,2),(3,3)],[(0,2),(0,3),(0,4),(1,4),(1,5)],[(2,2),(2,3),(2,4),(3,4),(3,5)]]

theorem legal3 : validFactor board division3 = true := by decide +kernel

def division4 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2),(0,3),(1,3),(0,4)],[(3,1),(2,2),(3,2),(2,3),(3,3),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal4 : validFactor board division4 = true := by decide +kernel

def division5 : List Shape := [[(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(0,4),(1,4),(1,5)],[(2,0),(2,1),(3,1),(3,2),(1,3),(2,3),(3,3),(2,4),(3,4),(3,5)]]

theorem legal5 : validFactor board division5 = true := by decide +kernel

def division6 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2),(2,2),(0,3),(0,4)],[(3,1),(3,2),(1,3),(2,3),(3,3),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal6 : validFactor board division6 = true := by decide +kernel

def division7 : List Shape := [[(0,0),(0,1),(1,1),(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(1,5)],[(2,0),(2,1),(3,1),(1,2),(2,2),(3,2),(3,3),(2,4),(3,4),(3,5)]]

theorem legal7 : validFactor board division7 = true := by decide +kernel

def division8 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(0,2),(0,3),(1,3),(2,3),(0,4)],[(3,1),(1,2),(2,2),(3,2),(3,3),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal8 : validFactor board division8 = true := by decide +kernel

def division9 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(0,2),(2,2),(0,3),(2,3),(0,4)],[(3,1),(1,2),(3,2),(1,3),(3,3),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal9 : validFactor board division9 = true := by decide +kernel

def division10 : List Shape := [[(0,0),(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(1,5)],[(2,0),(1,1),(2,1),(3,1),(2,2),(3,2),(2,3),(3,3),(3,4),(3,5)]]

theorem legal10 : validFactor board division10 = true := by decide +kernel

def division11 : List Shape := [[(0,0),(0,1),(0,2),(1,2),(2,2),(0,3),(0,4),(1,4),(2,4),(1,5)],[(2,0),(1,1),(2,1),(3,1),(3,2),(1,3),(2,3),(3,3),(3,4),(3,5)]]

theorem legal11 : validFactor board division11 = true := by decide +kernel

def division12 : List Shape := [[(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(1,5)],[(2,0),(1,1),(2,1),(3,1),(1,2),(2,2),(3,2),(3,3),(3,4),(3,5)]]

theorem legal12 : validFactor board division12 = true := by decide +kernel

def division13 : List Shape := [[(0,0),(0,1),(0,2),(2,2),(0,3),(2,3),(0,4),(1,4),(2,4),(1,5)],[(2,0),(1,1),(2,1),(3,1),(1,2),(3,2),(1,3),(3,3),(3,4),(3,5)]]

theorem legal13 : validFactor board division13 = true := by decide +kernel

def division14 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(0,3),(1,3)],[(2,2),(3,2),(2,3),(3,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal14 : validFactor board division14 = true := by decide +kernel

def division15 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(0,2),(0,3),(1,3),(2,3)],[(1,2),(2,2),(3,2),(3,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal15 : validFactor board division15 = true := by decide +kernel

def division16 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(0,3)],[(3,2),(1,3),(2,3),(3,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal16 : validFactor board division16 = true := by decide +kernel

def division17 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(2,2),(3,2),(2,3),(3,3)],[(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal17 : validFactor board division17 = true := by decide +kernel

def division18 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(3,2),(1,3),(2,3),(3,3)],[(0,2),(1,2),(2,2),(0,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal18 : validFactor board division18 = true := by decide +kernel

def division19 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(3,2),(1,3)],[(2,2),(0,3),(2,3),(3,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal19 : validFactor board division19 = true := by decide +kernel

def division20 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(1,2),(2,2),(3,2),(3,3)],[(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal20 : validFactor board division20 = true := by decide +kernel

def division21 : List Shape := [[(0,0),(2,0),(0,1),(1,1),(2,1),(3,1),(0,2),(2,2),(3,2),(2,3)],[(1,2),(0,3),(1,3),(3,3),(0,4),(1,4),(2,4),(3,4),(1,5),(3,5)]]

theorem legal21 : validFactor board division21 = true := by decide +kernel

def tilings : List (List Shape) := [division0,division1,division2,division3,division4,division5,division6,division7,division8,division9,division10,division11,division12,division13,division14,division15,division16,division17,division18,division19,division20,division21]

theorem twentyTwoDistinct : board.length = 20 ∧ conn board = true ∧ tilings.length = 22 ∧ allDifferent (tilings.map (fun t => t.headD [])) = true := by decide +kernel

end HamiltonTwenty

open HamiltonTwenty

/-- One 20-cell connected board admits 22 distinct certified prime factors.
The witnesses are actual partitions of integer lattice cells. -/
theorem HamiltonTwenty.exists_board_with_twenty_two_prime_factors :
    ∃ (b : Shape) (partitions : List (List Shape)),
      b.length = 20 ∧ conn b = true ∧ b.Nodup ∧ partitions.length = 22 ∧
      partitions.all (validFactor b) = true ∧
      allDifferent (partitions.map (fun t => t.headD [])) = true := by
  obtain ⟨size, connected, count, distinct⟩ := twentyTwoDistinct
  refine ⟨board, tilings, size, connected, ?_, count, ?_, distinct⟩
  · decide +kernel
  · simp only [tilings, List.all_cons, List.all_nil, legal0, legal1, legal2, legal3, legal4, legal5, legal6, legal7, legal8, legal9, legal10, legal11, legal12, legal13, legal14, legal15, legal16, legal17, legal18, legal19, legal20, legal21]
    rfl

#print axioms HamiltonTwenty.exists_board_with_twenty_two_prime_factors
