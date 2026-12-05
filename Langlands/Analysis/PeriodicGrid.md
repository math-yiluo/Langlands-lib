# Grids of boxes and periodic bump functions adapted to a lattice

Module `Langlands.Analysis.PeriodicGrid`, namespace `Langlands.Analysis.PeriodicGrid`.

Throughout, `E` is a real normed space with a basis `b` indexed by a finite type `J`; `zⱼ`
denotes the `j`-th coordinate `b.repr z j` of `z ∈ E`, and `Λ` the lattice of the points
`latticePoint b m = ∑ⱼ mⱼ bⱼ`, `m : J → ℤ` (from `Langlands.Analysis.PeriodicFourier`). A
cover `W : ι → Set E` is called periodic when `z + λ ∈ W i ↔ z ∈ W i` for all `i`,
`λ ∈ Λ`, `z`.

The module provides the elementary geometry used to glue local data on a periodic open
cover of `E` along a grid: a cover of `E` by small open convex boxes, indexed by `ℤ^J`,
whose intersection pattern is the adjacency structure of
`Langlands.Combinatorics.GridCocycle`, and smooth nonnegative periodic bump functions that
have no common zero and are supported near the `Λ`-translates of one box.

## Boxes

For a natural number `M` (the grid has mesh `1/M` in the coordinates) and `k : J → ℤ`:

- `gridBox b M k = {z | ∀ j, |M zⱼ - kⱼ| < 3/4}`.
- `gridPoint b M x = ∑ⱼ (xⱼ / M) • bⱼ` for `x : J → ℝ`, the point with coordinates `xⱼ/M`
  (`repr_gridPoint`).

Results:

- `repr_latticePoint`: the coordinates of `latticePoint b m` are `m`.
  `continuous_repr_apply`: coordinates are continuous.
- `isOpen_gridBox`, `convex_gridBox`: boxes are open and convex (an intersection of preimages
  of open intervals under linear forms).
- `mem_gridBox_round`: `z` lies in the box whose index is `k j = round (M zⱼ)`; so the boxes
  cover `E`.
- `adj_of_mem_gridBox`: if two boxes `k`, `k'` have a common point then `|kⱼ - k'ⱼ| < 3/2`,
  hence `Adj k k'`.
- `gridPoint_mem_gridBox`, `abs_centroid_sub_lt`, `centroid_mem_gridBox`: if `k` is adjacent
  to `k'` and to `k''`, the point with grid coordinates `(kⱼ + k'ⱼ + k''ⱼ)/3` lies in
  `gridBox b M k` (each coordinate differs from `kⱼ` by at most `2/3 < 3/4`). Applied to a
  pairwise adjacent triple, this gives a common point of the three boxes;
  `centroid_mem_gridBox_inter` states this for a pairwise adjacent triple `k, k', k''`.
- `gridBox_add_latticePoint`: `z + latticePoint b m ∈ gridBox b M (k + M • m)` if and only
  if `z ∈ gridBox b M k`.
- `gridBox_subset_ball`: for `M ≠ 0`, `gridBox b M k` lies in the ball of radius
  `(∑ⱼ ‖bⱼ‖ + 1)/M` around the point with grid coordinates `k`.
- `exists_ball_subset_of_periodic` (**Lebesgue number of a periodic open cover**): for a
  periodic open cover `W` of `E` there is `δ > 0` such that every ball of radius `δ` lies in
  some `W i`. The cover is not assumed finite. Proof: the image `K` of the unit cube `[0,1]^J`
  under `x ↦ ∑ xⱼ bⱼ` is compact, so Mathlib's `lebesgue_number_lemma_of_metric` gives `δ`
  for `K`; an arbitrary `z` is the sum of a point of `K` (coordinates `fract zⱼ`) and the
  lattice point with coordinates `⌊zⱼ⌋`, and periodicity transports the ball.
- `exists_gridBox_subset`: for a periodic open cover there is `M ≥ 2` such that every box
  `gridBox b M k` lies in some member of the cover (take `M > (∑ⱼ ‖bⱼ‖ + 1)/δ` and use the
  two previous results).

## Bumps

Let `g = expNegInvGlue` (Mathlib's smooth function, zero on `(-∞, 0]` and positive on
`(0, ∞)`).

- `bumpCos M t = g(cos (2π t / M) - cos (5π / (4M)))`: smooth (`contDiff_bumpCos`),
  nonnegative (`bumpCos_nonneg`), and invariant under `t ↦ t + M n` for `n ∈ ℤ`
  (`bumpCos_add_mul`, for `M ≠ 0`).
- `cos_gt_of_abs_le_half`, `bumpCos_pos`: for `M ≥ 2` and `|s| ≤ 1/2`, `bumpCos M s > 0`
  (the angle `2π|s|/M ≤ π/M` is smaller than `5π/(4M) ≤ π`, and the cosine is strictly
  decreasing on `[0, π]`).
- `exists_abs_sub_le_of_cos_ge`: for `M ≥ 2`, if `cos (2π t / M) ≥ cos (5π/(4M))` then
  `|t - M n| ≤ 5/8` for some `n ∈ ℤ` (namely `n = round (t/M)`; then `s = t - M n` has
  `|s| ≤ M/2`, so `2π|s|/M ∈ [0, π]`, and the cosine comparison forces `|s| ≤ 5/8`).
- `gridBump b M q z = ∏ⱼ bumpCos M (M zⱼ - qⱼ)` for `q : J → ℤ`: smooth
  (`contDiff_gridBump`), nonnegative (`gridBump_nonneg`) and `Λ`-periodic
  (`isPeriodic_gridBump`, for `M ≠ 0`).
- `gridReps M`: the finite set of `q : J → ℤ` with `0 ≤ qⱼ < M` for every `j`.
- `exists_gridBump_pos`: for `M ≥ 2` and every `z` there is `q ∈ gridReps M` with
  `gridBump b M q z > 0`; namely `qⱼ = kⱼ mod M` with `kⱼ = round (M zⱼ)`, using
  `|M zⱼ - kⱼ| ≤ 1/2` and the invariance of `bumpCos` under shifts by `M ℤ`.
- `exists_isClosed_gridBump`: for `M ≥ 2`, if a set `S` contains `gridBox b M (q + M • m)`
  for every `m : J → ℤ` (that is, all `Λ`-translates of `gridBox b M q`, by
  `gridBox_add_latticePoint`), then there is a closed set `C ⊆ S` outside which
  `gridBump b M q` vanishes. Here `C` is the set where every factor has
  `cos (2π (M zⱼ - qⱼ)/M) ≥ cos (5π/(4M))`; on `C`, `|M zⱼ - qⱼ - M nⱼ| ≤ 5/8 < 3/4` for some
  `n`, so `z ∈ gridBox b M (q + M • n)`, while off `C` some factor of the product is `0`.
