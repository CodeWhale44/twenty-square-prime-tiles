# Twenty-two prime factors on a twenty-square board

Draw four rows of five squares, shifting the second and fourth rows one square to the right. The same connected board admits 22 distinct prime tile shapes. Four identical copies fill it for each of the four pentominoes. Two copies fill it for each of the eighteen ten-square shapes. Rotations and reflections are allowed.

The Lean theorem `HamiltonTwenty.exists_board_with_twenty_two_prime_factors` exhibits all 22 tilings. Its finite predicates check coverage, connectivity, sufficient primeness tests for the two tile sizes, and pairwise incongruence. The project's separate exhaustive calculations concern optimality and uniqueness. This repository proves the construction. [Principia project and paper](https://www.principia-math.com/projects/55f45a30df4665df580167b61c71f30b)

## Check the proof

On Linux, install the Lean toolchain named in `lean-toolchain`, Python 3, Ruby and bubblewrap. From the repository root, run the commands below.

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
bash scripts/verify-comparator.sh
```

The formal statement is in `Challenge.lean`, with one intentional statement stub. `Solution.lean` supplies the proof. The comparator checks the advertised statement, its dependent definitions, the permitted axioms and the solution replay. Its configuration allows zero definition holes. The verifier uses Lean's kernel and the NanoDa and con-ron kernels bundled with Lean 4.35.0-rc2. The local Lean 4.33.1 build reported zero axiom dependencies for the theorem. GitHub Actions records the result of the pinned-toolchain run.

The checker scripts originate in the [Principia template at commit da848af](https://github.com/PrincipiaMathOrg/PrincipiaTemplate/tree/da848aff2c509e82aae4426a82f50dc525928013). This development imports Lean core and has no external Lake packages. The only change to the comparator script is removal of the Mathlib cache download. CI runs one standard Ubuntu job with read-only repository access, GitHub caching and Mathlib caching disabled, and no artifact upload.

## Contributions and license

Jared Whalen started MathResearch and requested this investigation. OpenAI Codex developed the mathematics, wrote and checked the code, and prepared the exposition. Gordon Hamilton posed the extremal question. Drake Thomas documented the prime-polyomino convention. Historical priority for this factor count remains undetermined. [Hamilton's sequence](https://oeis.org/A380455) · [Prime polyominoes](https://oeis.org/A342430)

The formalization is released under the [Apache License 2.0](LICENSE).
