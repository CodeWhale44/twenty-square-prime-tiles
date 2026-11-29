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

end HamiltonTwenty

open HamiltonTwenty

/-- One 20-cell connected board admits 22 distinct certified prime factors.
The witnesses are actual partitions of integer lattice cells. -/
theorem HamiltonTwenty.exists_board_with_twenty_two_prime_factors :
    ∃ (b : Shape) (partitions : List (List Shape)),
      b.length = 20 ∧ conn b = true ∧ b.Nodup ∧ partitions.length = 22 ∧
      partitions.all (validFactor b) = true ∧
      allDifferent (partitions.map (fun t => t.headD [])) = true := by
  sorry
