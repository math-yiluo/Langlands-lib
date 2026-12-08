# The residue criterion for the class theta Mellin transform

Module `Langlands.Global.Hecke.HeckeResidue`, namespace `Langlands.Global.HeckePoles`.

Let `χ` be a Hecke character of a number field `K` (`HeckeCharacter K`), with archimedean
components presented by real data `dR` and complex data `dC` (hypotheses `hR`, `hC`), and let
`χV = mixedChar dR dC` be the corresponding character of the mixed space `V = mixedSpace K`,
with norm `N = mixedEmbedding.norm`. Write `n = finrank ℝ V = [K : ℚ]` and
`e = ∑_{v real} t_v + 2 ∑_{v complex} u_v` for the total exponent of the presentations
(`scalingExponent dR dC`), so that `χV (r • x) = r^e χV x` for `r > 0`.

The Mellin transform of a theta series on the fundamental cone (`Hecke.DyadicCone.ThetaData`,
module `Langlands.Global.Hecke.ConeMellin`) is `M = E₁ + E₂ + B·Ĩ(s-1) - A·Ĩ(s)`. The module
`Langlands.Global.Hecke.ConeMellinPoles` shows that at every `w` with `e + n w ≠ 0` the function
`Ĩ` agrees on a punctured neighbourhood of `w` with a function holomorphic at `w`, and that at
the unique point `s₀ = -e / n` its germ has at most a simple pole, with residue
`J(s₀) / (n log 2)`, where `J(s₀) = ∫_{piece 0} χV(x) N(x)^(s₀ - 1) dx` is the first-shell
integral (`T.J s₀`). The term `-A·Ĩ(s)` comes from the primal constant term. In the class theta
series of `χ` this constant term is `A_C = a_C(0) F(0)`, where
`a_C = thetaCoeff χ (classRepresentative C)` and `F = gaussF aR aC dR dC`. Summed over the ideal
classes `C` with the class factors as weights, the residue at `s₀` of these terms is therefore
`-R / (n log 2)`, with residue numerator
`R = (∑_C classFactor χ (classRepresentative C) s₀ · a_C(0)) · F(0) · J(s₀)`.
The main result `residue_ne_zero_iff` shows that `R ≠ 0` exactly when the idele character
`χ ‖·‖^{s₀}` is trivial.

## Provenance

Internal. It formalizes the part of the classical pole analysis of the completed Hecke
`L`-function that concerns the primal constant term: at the point `s₀` with `e + n s₀ = 0`,
the contribution of this term to the residue is nonzero exactly when `χ ‖·‖^{s₀}` is trivial.
The dual constant term, through `B·Ĩ(s-1)`, is responsible for the other possible pole, at the
point with `e + n (s₀ - 1) = 0`, where `χ ‖·‖^{s₀}` can be the idele norm; it is not treated
here. The statement is in the form needed by the Library's construction of the Mellin transform
through class theta series. See E. Hecke, *Eine neue Art von Zetafunktionen und
ihre Beziehungen zur Verteilung der Primzahlen II*, Math. Z. 6 (1920), and J. Tate, *Fourier
analysis in number fields and Hecke's zeta-functions*, 1950 (printed in Cassels–Fröhlich,
*Algebraic Number Theory*, 1967). The class sum is handled by the orthogonality of characters of
the finite ideal class group.

## Definitions

- `scalingExponent dR dC : ℂ`: the sum of the exponents of the real presentations plus twice the
  sum of the exponents of the complex presentations.

## Main results

The constant theta coefficient:

- `thetaFactor_zero_eq_zero`, `thetaFactor_zero_eq_one`: the local theta factor at `0` is `0` at a
  place where `χ_v` has nonzero multiplicative conductor and `1` where the conductor is zero.
- `thetaCoeff_zero_of_ramified`, `thetaCoeff_zero_of_unramified`: hence
  `thetaCoeff χ d 0 = 0` if some finite component of `χ` has nonzero conductor, and
  `thetaCoeff χ d 0 = 1` if all conductors are zero.

The class factor:

- `classFactor_add`, `classFactor_zero`: `classFactor χ (d + e) s = classFactor χ d s ·
  classFactor χ e s` and `classFactor χ 0 s = 1`.

The archimedean character:

- `mixedChar_smul`: `χV (r • x) = exp(log r · e) · χV x` for `r > 0`.
- `norm_eq_one_of_forall`: a point all of whose coordinates have absolute value `1` has norm `1`.
- `parity_eq_zero`, `weight_eq_zero`: if `χV y · N(y)^s = 1` for every `y` with `N y ≠ 0`, every
  real parity and every complex weight of the presentations is `0`.
- `gaussF_zero_eq_one`: under the same hypothesis, `gaussF aR aC dR dC 0 = 1`.
- `mixedChar_mul_cpow_eq_one`: if `χV t = 1` whenever `N t = 1`, and `e + n s = 0`, then
  `χV y · N(y)^s = 1` for every `y` with `N y ≠ 0`.
- `scalingExponent_add_eq_zero`: conversely, if `χV y · N(y)^s = 1` for every `y` with
  `N y ≠ 0`, then `e + n s = 0`.

Global characters (with the presentation hypotheses `hR`, `hC`):

- `mixedChar_units`: if every finite component of `χ` has conductor zero, then
  `χV (mixedEmbedding K u) = 1` for every global unit `u`.
- `classFactor_principalDivisor`: if every finite component of `χ` has conductor zero and
  `χV y · N(y)^s = 1` for every `y` with `N y ≠ 0`, then `classFactor χ (principalDivisor a) s = 1`
  for every `a : Kˣ`.
- `classFactor_eq_of_divisorClass_eq`: under the same hypotheses, `classFactor χ d s` depends
  only on the ideal class `divisorClass d`.
- `classFactor_eq_one_of_sum_ne_zero` (orthogonality): under the same hypotheses, if
  `∑_C classFactor χ (classRepresentative C) s ≠ 0`, then `classFactor χ d s = 1` for every
  finite divisor `d`.

The first-shell integral, for theta data `T` on `Hecke.fundamentalDyadicCone` with weight
`T.χ = χV`:

- `volume_piece_zero_pos`: the first dyadic shell `piece 0` of the fundamental cone has positive
  volume.
- `J_ne_zero`: if `χV y · N(y)^s = 1` for every `y` with `N y ≠ 0`, then `T.J s ≠ 0`.
- `J_eq_zero_of_mixedChar_ne_one`: if every finite component of `χ` has conductor zero and
  `χV t ≠ 1` for some `t` with `N t = 1`, then `T.J w = 0` for every `w`.

The residue criterion:

- `scalingExponent_add_eq_zero_of_trivial`: if `χ ‖·‖^s` is trivial, then `e + n s = 0`.
- `residue_ne_zero_iff`: if `e + n s₀ = 0`, then
  `(∑_C classFactor χ (classRepresentative C) s₀ · thetaCoeff χ (classRepresentative C) 0) ·
  gaussF aR aC dR dC 0 · T.J s₀ ≠ 0` if and only if
  `χ(x) ‖x‖^{s₀} = 1` for every idele `x`.

## Implemented proof

- `thetaFactor_zero_eq_zero`, `thetaFactor_zero_eq_one`: the theta factor at `0` is the local
  Euler test function evaluated at `0` (`eulerTest_coe`). When the conductor is nonzero this
  function is supported on the integral units, which do not contain `0`. When the conductor is
  zero it is `1` on the integers (`eulerTest_eq_one_of_mem`). The theta coefficient is the
  finite product of the theta factors (`mulSupport_thetaFactor_finite`), so it vanishes as soon as one factor does.
- `classFactor_add`: extend the three products defining the class factors to the union of the
  supports of `d` and `e`, and use `zpow_add₀`; the local factors are nonzero.
- `mixedChar_smul`: write `r • x = (r • 1) * x` and use multiplicativity of
  `Hecke.mixedCharFun`. At `r • 1` each real factor is `r^{t_v} = exp(log r · t_v)` and each
  complex factor is `|r|^{2 u_v} = exp(log r · 2 u_v)`; the product of the exponentials is
  `exp(log r · e)`.
- `parity_eq_zero`: test the hypothesis on the point that is `-1` at the real place `v₀` and `1`
  elsewhere. It has norm `1`, and `χV` takes the value `(-1)^{p}` there, where `p` is the parity
  at `v₀`, so `p = 0`.
- `weight_eq_zero`: if the weight `k` at the complex place `v₀` were nonzero, the point that is
  `z = exp(π i / k)` at `v₀` and `1` elsewhere has norm `1` and `χV` value `z^k = -1`.
- `gaussF_zero_eq_one`: with all parities and weights `0`, every local Gaussian is `1` at the
  origin.
- `mixedChar_mul_cpow_eq_one`: put `r = N(y)^{1/n}` and `t = r⁻¹ • y`. Then `N t = 1`
  (`mixedEmbedding.norm_smul`), so `χV y = exp(log r · e)` by `mixedChar_smul`, while
  `N(y)^s = exp(n log r · s)`. The product is `exp(log r · (e + n s)) = 1`.
- `scalingExponent_add_eq_zero`: with `c = e + n s`, testing the hypothesis on `exp(x) • 1` gives
  `exp(x c) = 1` for every real `x`. Differentiating at `x = 0` gives `c = 0`.
- `mixedChar_units`: the product formula `finprod_finiteComponent_localUnit` gives
  `∏_{v ∤ ∞} χ_v(a) = χV(a)⁻¹`, a product over the finite places, for the image `a` of the unit. Each local factor is `1`, because `χ_v` is
  unramified (`character_eq_one_of_conductor_eq_zero`) and `a` is a local unit
  (`principalDivisor_units_map`).
- `classFactor_principalDivisor`: choose a finite set `S` of places outside which `a` is a local
  unit with `χ_v(a) = 1` (`exists_finset_finiteComponent_localUnit_eq_one`). Over `S`, the
  product formula gives `∏_{v ∈ S} χ_v(π_v)^{div(a)(v)} = χV(a)⁻¹` (`finiteComponent_eq_zpow`,
  `ord_localUnit`), and `mixedNorm_cpow_eq_prod` gives
  `∏_{v ∈ S} q_v^{-s div(a)(v)} = N(a)^{-s}`. The class factor of `div(a)` is the product of
  these two, `(χV(a) N(a)^s)⁻¹ = 1`.
- `classFactor_eq_of_divisorClass_eq`: `d - e` is principal (`sub_mem_principalDivisors_iff`),
  and `classFactor_add` with `classFactor_principalDivisor` gives the claim.
- `classFactor_eq_one_of_sum_ne_zero`: by the previous lemma and `classFactor_add`, the map
  `C ↦ classFactor χ (classRepresentative C) s` is a homomorphism from the ideal class group to
  `ℂ`. Its sum over the group is nonzero, so it is trivial (`sum_hom_units_eq_zero`). Then
  `classFactor χ d s` equals its value at `divisorClass d`, which is `1`.
- `volume_piece_zero_pos`: if `piece 0` had volume zero, so would every shell
  `piece (-j) = 2^{-j} • piece 0` (`zpow_smul_mem_piece_iff`, `Measure.addHaar_smul`), and hence
  their union, the part `fundamentalCone.normLeOne K` of the cone of norm at most `1`
  (`lower_eq_iUnion`). Its volume is `2^{r₁} π^{r₂} Reg_K > 0`
  (`fundamentalCone.volume_normLeOne`, `Units.regulator_pos`).
- `J_ne_zero`: on `piece 0` the integrand `χV(x) N(x)^{s-1}` equals the positive real function
  `N(x)⁻¹`, so `J(s)` is the real integral of `N⁻¹` over `piece 0`. Since `N ≤ 1` there, this
  integral is at least the volume of `piece 0` (`setIntegral_mono_on`), which is positive and
  finite.
- `J_eq_zero_of_mixedChar_ne_one`: `piece 0` is the intersection of the fundamental cone with the
  shell `S₀ = {2^{-n} < N ≤ 1}` (`piece_zero_eq_shell`), so `J(w)` is the integral over the cone
  of `h = 1_{S₀} · χV · N^{w-1}`. This function is invariant under the units, by
  `mixedChar_units` and `mixedEmbedding.norm_unit_smul`, and satisfies `h(t x) = χV(t) h(x)`
  since `N t = 1`. As `χV(t) ≠ 1`, the integral vanishes by
  `Hecke.setIntegral_fundamentalCone_eq_zero_of_comp_mul`.
- `scalingExponent_add_eq_zero_of_trivial`: combine `mixedChar_mul_cpow_of_trivial` with
  `scalingExponent_add_eq_zero`.
- `residue_ne_zero_iff`: suppose the product is nonzero. If some conductor were nonzero, every
  `thetaCoeff χ d 0` would vanish and so would the sum; hence `χ` is unramified, and each
  `thetaCoeff χ d 0` is `1`. If `χV t ≠ 1` for some `t` of norm `1`, then `J(s₀) = 0`; hence
  `χV = 1` on the norm-one points, and `mixedChar_mul_cpow_eq_one` gives
  `χV y N(y)^{s₀} = 1` for all `y` of nonzero norm. The class sum is nonzero, so every class
  factor is `1` by orthogonality, and `trivial_iff` gives triviality. Conversely, if
  `χ ‖·‖^{s₀}` is trivial, then every class factor and every theta coefficient at `0` is `1`, so
  the class sum is the class number. Moreover `gaussF aR aC dR dC 0 = 1`, and `J(s₀) ≠ 0` by
  `J_ne_zero`.
