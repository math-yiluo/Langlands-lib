# A convex equivariant cover of the negative-line ball

Let `n = r + 1` and let `Δ` be a discrete subgroup of the norm-one group
`G = HarrisUnitaryGroup (r + 1) I d` with compact left quotient. `G` acts on the negative-line
ball `X = HarrisNegativeBall r`, the points `z ∈ ℂ^r` with `∑ |zᵢ|² < 1`, by fractional linear
maps. Write `M g = harrisUnitaryMatrix g d` for the distinguished matrix of `g`. Then
`(g · z)ᵢ = (M g (z, 1))ᵢ / (M g (z, 1))_last`. This file covers the ball by the
`Δ`-translates of a smaller ball centred at the origin and checks the hypotheses of the
finiteness criterion `finite_groupCohomology_of_cechCover` (module
`Langlands.Analysis.CechGroupCohomology`) for this cover. The one hypothesis it does not
check is exactness of the Čech complex, which it takes from `ConvexCoverCechExactStatement`
(module `Langlands.Analysis.ConvexCoverCechStatement`).

## The last homogeneous coordinate

* The squared norm from `HarrisUnitaryBall` is `harrisBallNormSq z = ∑ᵢ |zᵢ|²` (`harrisBallNormSq_nonneg`,
  `continuous_harrisBallNormSq`).
* `harrisBallDenominator g z` is the last entry `ℓ_g(z)` of `M g (z, 1)`. By
  `harrisBallDenominator_eq` it is the affine function
  `∑ⱼ (M g)_{last, j} zⱼ + (M g)_{last, last}`. It is continuous
  (`continuous_harrisBallDenominator`) and preserves affine combinations
  (`harrisBallDenominator_combo`).
* The matrix `M g` preserves the Hermitian form `∑ᵢ |yᵢ|² − |y_last|²` of signature `(r, 1)`
  (Library: `harrisUnitaryMatrix_preserves_signature`). Applied to `y = M g (z, 1)` this gives
  `∑ᵢ |yᵢ|² = |z|² − 1 + |ℓ_g(z)|²` (`harrisBall_sum_normSq`). On the ball the left side is
  `≥ 0` and `|z|² − 1 < 0`, so `ℓ_g(z) ≠ 0` (`harrisBallDenominator_ne_zero`).
* Dividing by `|ℓ_g(z)|²` gives
  `|g · z|² = (|z|² − 1 + |ℓ_g(z)|²) / |ℓ_g(z)|²` (`harrisBallNormSq_smul`). Hence
  `|g · z|² < τ` holds exactly when `|z|² + (1 − τ) |ℓ_g(z)|² < 1`
  (`harrisBallNormSq_smul_lt_iff`).

## The cover

For `τ : ℝ` and `γ ∈ Δ`, `harrisBallCechCover Δ τ γ` is the set of `z ∈ ℂ^r` with
`|z|² + (1 − τ) |ℓ_{γ⁻¹}(z)|² < 1`. By `mem_harrisBallCechCover_iff`, a point `x` of the ball
lies in it exactly when `|γ⁻¹ · x|² < τ`. So for `τ ≤ 1` the set is the translate
`γ · {x ∈ X | |x|² < τ}`, viewed in `ℂ^r`.

* Each set lies in the ball when `τ ≤ 1` (`harrisBallCechCover_subset`) and is open
  (`isOpen_harrisBallCechCover`).
* Each set is convex when `τ ≤ 1` (`convex_harrisBallCechCover`). The function
  `z ↦ |z|² + (1 − τ) |ℓ(z)|²` is convex: `|·|²` is convex, `ℓ` is affine, and
  `|a u + b v|² ≤ a |u|² + b |v|²` for `a, b ≥ 0` with `a + b = 1`. A strict sublevel set of
  a convex function is convex.
* The ordered nerve is stable under left translation of the indices
  (`isCechTranslationInvariant_harrisBallCechCover`): if `z` lies in every `U (σᵢ)`, then
  `g · z` lies in every `U (g σᵢ)`.
* For `0 < τ`, `U 1` contains the origin (`nonempty_harrisBallCechCover_one`).
* For `τ < 1`, only finitely many `U γ` meet `U 1` (`finite_harrisBallCechCover`). If `z`
  lies in both, then `z` and `γ⁻¹ · z` both lie in the compact set
  `K = {x ∈ X | |x|² ≤ τ}`, so `γ K ∩ K` is nonempty. Proper discontinuity of the action of
  `Δ` on the ball (Library: `properlyDiscontinuousSMul_harrisBall`) leaves only finitely
  many such `γ`.
* `exists_harrisBall_radius` gives some `τ ∈ (0, 1)` such that `{|x|² < τ}` meets every
  `Δ`-orbit. The Library theorem `exists_isCompact_harrisBall_orbit_cover` provides a
  compact set `C` meeting every orbit. If `C` is nonempty, `|·|²` attains a maximum `m < 1`
  on `C`, and `τ = (m + 1) / 2` works. The case of an empty `C` is vacuous, since every
  point of the ball has a translate in `C`. For such `τ` the sets cover the ball (`iUnion_harrisBallCechCover`), and the
  union is convex (Library: `convex_harrisNegativeBallSet`).

## Finiteness of group cohomology

`finite_groupCohomology_harrisBall` assumes `ConvexCoverCechExactStatement` (at universe
level `0`) and proves that `H^q(Δ; W)` is finite-dimensional for every finite-dimensional
complex representation `W` of `Δ` and every `q`. With `τ` from `exists_harrisBall_radius`,
the statement applies to the cover of `ℂ^r`, viewed as a finite-dimensional real normed
space, indexed by `Δ`, with `W` viewed as a real vector space. It makes `0`-cocycles
constant and higher cocycles coboundaries. `finite_groupCohomology_of_cechCover` then
concludes with the facts above.

The cover consists of Bergman balls, the translates of a ball about the origin. In this
affine model of the complex ball they are Euclidean-convex. The comparison of group
cohomology with invariant forms in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, 2nd ed., VII.2.2, printed p. 140 (registered source
`borel-wallach-2000-continuous-cohomology-2nd-ed`), first treats a free action, whose
quotient is a manifold, and then passes to a torsion-free normal subgroup of finite index.
Indexing the cover by `Δ` itself makes the action on the vertices free even when `Δ` has
torsion, so no such subgroup is needed here.
