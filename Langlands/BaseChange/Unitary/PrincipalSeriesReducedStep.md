# Reduced simple steps of the spherical intertwining integral

Let `B` be Borel data `(M, U, P)` with level `K` and opposite unipotent subgroup `Ū` of a
locally compact nonarchimedean group `G`, and let `s` be a Weyl representative with
intertwining radical `U_s = U ∩ s Ū s⁻¹`. Let `L` be a nonarchimedean local field with
valuation ring `O_L`, valuation `ord = FML.ord L`, residue cardinality `q_L`, absolute value
`|·| = BaseChange.residueAbsoluteNNReal L` (so `|ϖ| = q_L⁻¹`), and uniformizer
`ϖ = LocalField.uniformizer L`. Let `e : L ≃ₜ U_s` be a homeomorphism with
`e(a + b) = e(a) e(b)` and `e(a) ∈ K ↔ a ∈ O_L`.

This module reduces the hypotheses of the rank-one computation
`IsIwasawa.hasSphericalIntegral_rankOneReduced` (module `PrincipalSeriesRankOneReduced`) and
of the factorization step `hasSphericalIntegral_mul` (module
`PrincipalSeriesIntertwiningFactorization`) to two pieces of data that are easy to check in a
matrix group: a coordinate function `κ` on `U` and a coroot `h`. This is the rank-one
reduction of Casselman, *The unramified principal series of p-adic groups I. The spherical
function*, Compositio Math. 40 (1980), §3, for a reduced root whose root group is the
additive group of `L`.

## Coordinate

A coordinate is a function `κ : G → L` with

* `hκe`: `κ(e(a)) = a`;
* `hκmul`: `κ(u v) = κ(u) + κ(v)` for `u, v ∈ U`;
* `hκker`: for `u ∈ U`, `κ(u) = 0 ↔ s⁻¹ u s ∈ U`;

and, where stated, `κ` continuous (`hκc`) and `κ(U ∩ K) ⊆ O` (`hκK`).

* `stepComplement s` is the subgroup `N = U ∩ s U s⁻¹`; `mem_stepComplement` unfolds it.
* `param_zero`, `param_neg`: `e(0) = 1`, `e(-a) = e(a)⁻¹`.
* `coordinate_one`, `coordinate_inv`: `κ(1) = 0`, `κ(u⁻¹) = -κ(u)` on `U`.
* `mul_param_inv_mem_stepComplement`: `u e(κ u)⁻¹ ∈ N` for `u ∈ U`.
* `exists_stepComplement_mul`: every `u ∈ U` is `v c` with `v ∈ N` and `c ∈ U_s`.
* `conj_mem_of_stepComplement`: `s⁻¹ (x v x⁻¹) s ∈ U` for `x ∈ U_s` and `v ∈ N`.

  The last two are the hypotheses `hdec` and `hconj` of `hasSphericalIntegral_of_covariant`
  with `N = stepComplement s`.
* `stepProductEquiv`: for `n = s n'` with `n⁻¹ U_s n ⊆ Ū` (`hsub`) and
  `s U_{n'} s⁻¹ ⊆ U` (`hsub'`), the map `(y, c) ↦ s y s⁻¹ c` is a homeomorphism
  `U_{n'} × U_s ≃ₜ U_n`. Its inverse is `x ↦ (s⁻¹ x e(κ x)⁻¹ s, e(κ x))`.
  `stepProductEquiv_apply` records the formula.
* `coordinate_conj_mul`: `κ(s y s⁻¹ c) = κ(c)` when `y, c, s y s⁻¹ ∈ U`.
* `stepProductEquiv_mem_level`: given `hκK` and `e(a) ∈ K ↔ a ∈ O`, the image of `(y, c)`
  lies in `K` if and only if `y ∈ K` and `c ∈ K`. Together with `stepProductEquiv` this gives
  the hypotheses on the product decomposition in `hasSphericalIntegral_mul`.
* `isUnimodularModulus_of_param`: `U_s` is commutative, being the image of the additive group
  of `L`. Conjugation by any of its elements is therefore the identity, so `U_s` is
  unimodular. This is the hypothesis `hUn` of `hasSphericalIntegral_of_covariant`.

## Coroot

A coroot is a homomorphism `h : Lˣ →* M` with

* `hconj`: `h(x) e(a) h(x)⁻¹ = e(x² a)`;
* `hsconj`: `s⁻¹ h(x) s = h(x)⁻¹` (that is, `B.leviConj s.element (h x) = (h x)⁻¹`);
* `hunit`: `h(v) ∈ K` when `ord v = 0`;
* `hiw`: for `a ≠ 0` with `ord a < 0` there are `u ∈ U` and `k ∈ K` with
  `s⁻¹ e(a) = u h(a⁻¹) k`. In `SL_2` with `e(a) = x(a) = [[1, a], [0, 1]]`,
  `h(x) = diag(x, x⁻¹)` and `s = [[0, -1], [1, 0]]`, this is the identity
  `s⁻¹ x(a) = x(-a⁻¹) diag(a⁻¹, a) k` with `k = [[-1, 0], [-a⁻¹, -1]] ∈ SL_2(O_L)`.

The statements:

* `radicalModulus_coroot`: the Haar modulus of `h(x)` on `U_s` is
  `B.radicalModulus hMop s (h x) = |x²|`.
* `halfModulus_coroot`: given `hsconj` and the modulus identity
  `δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)` (`hδ`), `δ_B^{1/2}(h(x)) = |x|`.
* `IsIwasawa.iwasawaFunction_coroot_shell`: given also `hunit` and `hiw`, for
  `ord a = -k < 0`,

  `φ_χ(s⁻¹ e(a)) = q_L^{-k} z^k` with `z = χ(h(ϖ))`.

  This is the shell condition `hval` of `rankOneReduced_integral`.
* `IsIwasawa.hasSphericalIntegral_coroot`: with the coordinate and coroot hypotheses, `hδ`,
  the hypothesis `hMop` that `M` normalizes `Ū`, and `‖z‖ < 1`,

  `HasSphericalIntegral s χ ((1 - q_L⁻¹ z) / (1 - z))`, `z = χ(h(ϖ))`,

  that is, `∫_{U_s} φ_χ(s⁻¹ x g) dx = (1 - q_L⁻¹ z)/(1 - z) · φ_{sχ}(g)` for all `g`, with
  absolute convergence. This is Casselman's factor `c_α(χ)` for a reduced root.
* `IsIwasawa.hasSphericalIntegral_coroot_abs`: the same for `|χ|`, with `‖z‖` in place of `z`.

## Proofs

*Coordinate.* `u e(κ u)⁻¹` lies in `U`, and its coordinate is `κ(u) - κ(u) = 0`, so it lies
in `N` by `hκker`. This gives `U = N U_s`. For `x ∈ U_s` and `v ∈ N`, `x v x⁻¹ ∈ U` has
coordinate `κ(x) + 0 - κ(x) = 0`, so `s⁻¹ (x v x⁻¹) s ∈ U`. For `stepProductEquiv`, the
forward map lands in `U_n` because `n⁻¹ (s y s⁻¹ c) n = (n'⁻¹ y n')(n⁻¹ c n)` with both factors
in `Ū`. The inverse lands in `U_{n'} × U_s` by the same identity and `N`-membership of
`x e(κ x)⁻¹`. The two maps are inverse because `κ(s y s⁻¹ c) = κ(c)` (the first factor has
coordinate `0`). Both are continuous since `κ` and `e` are. `stepProductEquiv_mem_level`
reads off `c = e(κ(x))` from the coordinate, and `s ∈ K`.

*Coroot modulus.* Let `μ = radicalHaar s` and `ν = e⁻¹_* μ`. Then `ν` is an additive Haar
measure on `L` with `ν(O_L) = 1` (`isAddHaarMeasure_map_symm`, `levelHaarOn_level`). The
modulus `c` of `g = h(x)` satisfies `c · (Ad g)_* μ = μ`
(`HaarModulus.normalizerCharacter_smul_map`). By `hconj`, `e⁻¹ ∘ Ad g = (x² ·) ∘ e⁻¹`.
Pushing forward along `e⁻¹` and using `BaseChange.map_mul_residueAbsolute`
(`(x² ·)_* ν = |x²|⁻¹ ν`) gives `c |x²|⁻¹ ν = ν`. Evaluating at `O_L` gives `c = |x²|`.

*Half modulus.* By `hδ` at `h(x)` and `hsconj`, `δ_B^{1/2}(h x)⁻¹ |x|² = δ_B^{1/2}(h x)`. The
value `δ_B^{1/2}(h x)` is the positive square root `√δ_B(h x)`
(`ClosedSemidirect.Triple.halfModulus_apply`), so its square is `|x|²`, and it equals `|x|`.

*Shell values.* For `ord a = -k < 0`, `hiw` gives `s⁻¹ e(a) = u h(a⁻¹) k'`, so
`φ_χ(s⁻¹ e(a)) = δ_B^{1/2} χ(h(a⁻¹))` (`iwasawaFunction_eq`, `projection_combine`). Write
`a⁻¹ = ϖ^k w⁻¹` with `w = a ϖ^k`, where `ord w = 0`. Then `h(w) ∈ K` (`hunit`), so
`δ_B^{1/2} χ` is trivial on it (`sphericalCharacter_eq_one`). Also
`δ_B^{1/2} χ(h ϖ) = |ϖ| z = q_L⁻¹ z` by `halfModulus_coroot` and
`LocalField.residueNormalizedAbsoluteValue_uniformizer`. Hence the value is `(q_L⁻¹ z)^k`.

*c-factor.* `hasSphericalIntegral_coroot` and `_abs` apply
`hasSphericalIntegral_rankOneReduced` and `_abs` with `N = stepComplement s`,
`exists_stepComplement_mul`, `conj_mem_of_stepComplement`, `isUnimodularModulus_of_param` and
the shell values.
