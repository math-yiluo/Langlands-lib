# Simple steps along a multipliable root: the Heisenberg rank-one integral

This module computes the spherical intertwining integral along a simple Weyl representative `s`
whose intertwining radical `U_s` is a Heisenberg group with coordinates in `E × L`. Here `E` and
`L` are nonarchimedean local fields with `q_E = q_L²`. The result is Casselman's rank-one factor
for a root `α` such that `2α` is also a root,

`(1 - q_L⁻² z)(1 + q_L⁻¹ z) / (1 - z²)`, with `z = χ(h(ϖ_L))`,

where `h` is the coroot and `ϖ_L` a uniformizer of `L` (Casselman, *The unramified principal
series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3). The
motivating case is the quasi-split unitary group in three variables attached to an unramified
quadratic extension `E/L`. The module itself uses only the abstract hypotheses listed below.

It combines three modules:

* `PrincipalSeriesHeisenbergShell`: the integral over the shells of the Heisenberg levels;
* `PrincipalSeriesHeisenbergHaar`: Heisenberg charts (`HeisenbergShell.IsChart`) and the
  identification of the Haar measure of `U_s` with a product measure;
* `PrincipalSeriesStepRetraction`: the decomposition `U = U_s · (U ∩ s U s⁻¹)` given by a
  retraction of `U` onto `U_s`.

The reduction to an integral over `U_s` is `IsIwasawa.hasSphericalIntegral_of_covariant`
(module `PrincipalSeriesIntertwiningCovariance`).

As in `PrincipalSeriesHeisenbergHaar`, the module makes
`HarmonicAnalysis.GeneralLocalField.secondCountableTopology` a local instance, together with
`subgroupMeasurableSpace`.

## Normalized additive Haar measure

In the namespace `Langlands.BaseChange.Unitary.HeisenbergShell`, for a nonarchimedean local
field `F` with a Borel structure:

* `integerCompacts F`: the valuation ring `O_F` as a compact set with nonempty interior. It is
  compact by `IsNonarchimedeanLocalField.isCompact_closedBall` and open by
  `Valuation.isOpen_integer`.
* `integerHaar F`: the additive Haar measure `Measure.addHaarMeasure (integerCompacts F)`. The
  instance `isAddHaarMeasure_integerHaar` records that it is a Haar measure, and
  `integerHaar_integer` that `integerHaar F (O_F) = 1`.

## Standing hypotheses

The remaining results are in the namespace `Langlands.BaseChange.Unitary.PrincipalSeries.BorelData`.
`G` is a locally compact nonarchimedean group with Borel data `B`, `M` and `U` are the Levi and
the radical of the Borel subgroup, and `K` is the level. The results assume some of:

* `hMop : M ≤ N_G(B.opposite)`.
* A chart `P : E × L ≃ₜ U_s` with `hP : IsChart P τ`, such that `P(p) ∈ K` exactly when
  `p ∈ level E L 0 = O_E × O_L` (`hPK`).
* `ι : L → E` with `|ι(x)|_E = |x|_L²` (`hι`, normalized absolute values
  `BaseChange.residueAbsoluteNNReal`).
* The coroot, a homomorphism `h : Lˣ → M` with
  `h(x) P(a, t) h(x)⁻¹ = P(ι(x) a, x² t)` (`hconj`) and `s⁻¹ h(x) s = h(x)⁻¹` (`hsconj`).
* `hδ`: `δ_B^{1/2}(s⁻¹ m s) · δ_{U_s}(m) = δ_B^{1/2}(m)` for `m ∈ M`, where `δ_{U_s}` is
  `radicalModulus` (the Haar modulus of conjugation on `U_s`).
* `hunit`: `h(v) ∈ K` for every unit `v` of `O_L`.
* `hiw`: for `p` of least level `m + 1` (`p ∈ level E L (m + 1)`, `p ∉ level E L m`),
  `s⁻¹ P(p) = u h(y) k` for some `u ∈ U`, `k ∈ K` and `y ∈ Lˣ` with `ord_L y = m + 1`.
* A retraction `ρ : G → G` of `U` onto `U_s`: it maps `U` into `U_s`, is the identity on `U_s`,
  is multiplicative on `U`, and for `u ∈ U`, `ρ(u) = 1` exactly when `s⁻¹ u s ∈ U`
  (`hρU`, `hρid`, `hρmul`, `hρker`).

## Moduli of the coroot

* `radicalHaar_eq_map_heisenberg`: the normalized Haar measure `radicalHaar s` of `U_s` is the
  image under `P` of `integerHaar E × integerHaar L`. This is
  `IsChart.levelHaarOn_eq_map` with the normalizations `integerHaar_integer`.
* `radicalModulus_heisenberg`: `δ_{U_s}(h(x)) = |x|_L⁴`. In coordinates, conjugation by `h(x)` is
  the linear map `(a, t) ↦ (ι(x) a, x² t)`, which scales `integerHaar E × integerHaar L` by
  `(|ι(x)|_E |x²|_L)⁻¹` (`BaseChange.map_mul_residueAbsolute`, `Measure.map_prod_map`). Comparing
  this with `HaarModulus.normalizerCharacter_smul_map` on the set `U_s ∩ K`, which has volume
  one (`levelHaarOn_level`), gives `δ_{U_s}(h(x)) = |ι(x)|_E |x|_L² = |x|_L⁴`.
* `halfModulus_heisenberg`: under `hsconj` and `hδ`, `δ_B^{1/2}(h(x)) = |x|_L²`. By `hδ` at
  `h(x)` and `hsconj`, `δ_B^{1/2}(h(x))⁻¹ |x|_L⁴ = δ_B^{1/2}(h(x))`, so `δ_B^{1/2}(h(x))² = |x|_L⁴`.
  Both sides are nonnegative, so taking square roots gives the claim.

## The integral

In the namespace `IsIwasawa`, for `hB : B.IsIwasawa`:

* `heisenberg_integral`: assume `hP`, `hPK`, `q_E = q_L²` (`hq`), `‖z‖ < 1`, and that
  `φ_χ(s⁻¹ P(p)) = (q_L⁻² z)^(m+1)` for every `p` of least level `m + 1` (`hval`). Then the
  spherical integrand `x ↦ φ_χ(s⁻¹ x)` is integrable on `U_s` and
  `∫_{U_s} φ_χ(s⁻¹ x) dx = (1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)`. Proof: on `level E L 0`,
  `s⁻¹ P(p) ∈ K`, so the integrand is `φ_χ(1) = 1`. The function `Ψ = φ_χ(s⁻¹ P(·))` therefore
  satisfies the shell hypothesis of `HeisenbergShell.integral_eq`, which gives integrability and
  the value against `integerHaar E × integerHaar L`. `IsChart.integrable_levelHaarOn_iff` and
  `IsChart.integral_levelHaarOn` transport both to `radicalHaar s`.
* `iwasawaFunction_heisenberg_shell`: under `hMop`, `hδ`, the chart, coroot and `hunit`
  hypotheses and `hiw`, for `p` of least level `m + 1`,
  `φ_χ(s⁻¹ P(p)) = (q_L⁻² z)^(m+1)` with `z = χ(h(ϖ_L))`. Proof: write `s⁻¹ P(p) = u h(y) k` by
  `hiw` and `y = ϖ^(m+1) v⁻¹` with `v = ϖ^(m+1) y⁻¹` a unit. Then
  `φ_χ(s⁻¹ P(p)) = (δ_B^{1/2} χ)(h(ϖ))^(m+1)` (`iwasawaFunction_eq`, with
  `(δ_B^{1/2} χ)(h(v)) = 1` by `hunit`), and `δ_B^{1/2}(h(ϖ)) = |ϖ|_L² = q_L⁻²` by
  `halfModulus_heisenberg`.
* `heisenberg_shell_abs`: the shell values of `φ_{|χ|}` are `(q_L⁻² ‖z‖)^(m+1)`, by
  `sphericalCharacter_abs` and `iwasawaFunction_absHom`.
* `hasSphericalIntegral_heisenberg`: under all the standing hypotheses, `hq`, and
  `‖χ(h(ϖ_L))‖ < 1`,

  `hB.HasSphericalIntegral s χ ((1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²))`, `z = χ(h(ϖ_L))`.

  Proof: `hasSphericalIntegral_of_covariant` with the complement `B.stepComplement s`. Its
  hypotheses are supplied by `exists_stepComplement_mul_of_retraction` and
  `conj_mem_of_stepComplement_of_retraction` (from `ρ`), by unimodularity of `U_s`
  (`IsChart.isUnimodularModulus`), and by `heisenberg_integral` with the shell values of
  `iwasawaFunction_heisenberg_shell`.
* `hasSphericalIntegral_heisenberg_abs`: the same for `|χ|` (`UnramifiedCharacter.abs`), with
  constant `(1 - q_L⁻² ‖z‖)(1 + q_L⁻¹ ‖z‖)/(1 - ‖z‖²)`, using `heisenberg_shell_abs`.
