# Cocycles on the adjacency structure of the integer grid

Module `Langlands.Combinatorics.GridCocycle`, namespace
`Langlands.Combinatorics.GridCocycle`.

Grid points are functions `k : J → ℤ` for a type `J` (finite where sizes are used). Two
grid points are adjacent when all their coordinates differ by at most one. A family
`γ k k'` of elements of a group `G` is a cocycle when `γ k k'' = γ k k' * γ k' k''` for every
triple `k, k', k''` that is pairwise adjacent. The main theorem says that every cocycle is a
coboundary.

Geometrically, the open cubes of side `2r` with `1/2 < r < 1` centred at the grid points
cover `ℝ^J`; two of them meet exactly when their centres are adjacent, and three pairwise
meeting cubes have a common point. A cocycle in this sense is therefore a Čech `1`-cocycle
with constant coefficients in `G` for this cover, and the theorem is the vanishing of the
first Čech cohomology of the cover (whose nerve is contractible). The module does not use
this geometric description; the proof is combinatorial.

## Definitions

- `Adj k k'`: `|k j - k' j| ≤ 1` for every `j`.
- `step k`: the grid point with coordinates `k j - sign (k j)`, obtained by moving every
  coordinate one step towards `0`.
- `size k = ∑ⱼ |k j|` (as a natural number).
- `Below m k`: for every `j`, `m j = k j` or `m j = step k j`; that is, `m` is obtained from
  `k` by moving some coordinates one step towards `0`.
- `IsCocycle γ`: the cocycle condition on pairwise adjacent triples.
- `potential γ k`: defined by `potential γ 0 = 1` and
  `potential γ k = potential γ (step k) * γ (step k) k` for `k ≠ 0` (well-founded
  recursion on `size`). It is the product of `γ` along the path `0, …, step (step k),
  step k, k`.
- `meet k k'`: the grid point whose `j`-th coordinate is whichever of `k j`, `k' j` has
  the smaller absolute value (`k j` in case of a tie).

## Results

- `sign_cases`, `natAbs_sub_sign` (`|x - sign x| = |x| - 1`), `adj_refl`, `adj_symm`,
  `step_zero`, `below_self`, `step_below`, `adj_of_below`.
- `below_step_of_below`: if `Below m k` then `Below (step k) m`.
- `eq_zero_of_below_zero`, `size_lt_of_below` (`Below m k` and `m ≠ k` imply
  `size m < size k`), `size_step_lt`.
- `potential_eq`: the recursion equation of `potential` at `k ≠ 0`.
- `IsCocycle.self_eq_one` (`γ k k = 1`) and `IsCocycle.inv_eq`
  (`(γ k k')⁻¹ = γ k' k` for adjacent `k, k'`).
- `IsCocycle.eq_potential_of_below`: for a cocycle, `γ m k = (potential γ m)⁻¹ *
  potential γ k` whenever `Below m k`. The proof is by strong induction on `size k`: if
  `m ≠ k` then `k ≠ 0`, `step k`, `m`, `k` are pairwise adjacent with `Below (step k) m`
  and `size m < size k`, and the cocycle condition on this triple together with the
  recursion equation of `potential` gives the claim.
- `below_meet_left`, `below_meet_right`: for adjacent `k, k'`, `meet k k'` is below both.
- `IsCocycle.exists_eq_inv_mul` (**grid cocycles are coboundaries**): for a cocycle `γ`
  there is `β` with `γ k k' = (β k)⁻¹ * β k'` for all adjacent `k, k'`; namely
  `β = potential γ`. With `m = meet k k'`, the triple `k, m, k'` is pairwise adjacent, so
  `γ k k' = γ k m * γ m k' = (γ m k)⁻¹ * γ m k'`, and both factors are given by the
  previous result.
