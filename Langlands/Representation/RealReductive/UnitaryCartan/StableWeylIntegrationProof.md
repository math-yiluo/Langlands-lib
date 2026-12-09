# Proof of the stable Weyl integration formula near a regular point

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegrationProof`.

Let `ι` be a finite index type, `G = productUnitaryGroup ι n p` (the group `∏_i U(r_i, n - r_i)`
with `r_i = min(p_i, n)`, inside the units of `A = ProductMatrices ι n = ι → M_n(ℂ)`; no bound
on `p` is imposed, and a factor with `p_i ≥ n` is the compact group `U(n)`), `𝔤 = unitaryLie ι n p` its Lie
algebra, and for `δ ∈ G` let `H_δ = pointCentralizer ι n p δ` and
`𝔤_δ = unitaryCentralizerLie ι n p δ`. For `u ∈ H_δ` write
`D_δ(u) = weylDenominator 𝔤_δ u`, the determinant of `1 - Ad(u⁻¹)` on `𝔤 / 𝔤_δ`.

The module proves the statement `UnitaryStableWeylIntegrationStatement` of the module
`Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegration`:

- `unitaryStableWeylIntegration : UnitaryStableWeylIntegrationStatement ι n p`. For a Haar
  measure `μG`, `c > 0`, a regular point `γ₀` and orbit measures `M₀` of density `c` at `γ₀`, there
  are a neighbourhood `N` of the characteristic-polynomial coefficients `χ(γ₀)` and an open set `U`
  of regular points of `H_{γ₀}` containing `γ₀` such that, for every continuous `φ` vanishing off
  `N`, every test function `f` and every choice `S` of stable class measures of density `c` at the
  points of `U`,
  `∫_G f(g) φ(χ(g)) dμG = ∫_U φ(χ(u)) |D_{γ₀}(u)| SO_u(f) dμ₀(u)`, with `μ₀` the centralizer
  Haar measure of `M₀` and `SO_u(f) = (S u).stableOrbitalIntegral f`.
- `unitaryStableWeylIntegration_slice`: the same formula, with `N` and `U` chosen so that in
  addition two points of `U` with the same characteristic polynomials are equal, and every
  `g ∈ G` with `χ(g) ∈ N` is stably conjugate to a point of `U`; moreover, for every `φ`, `f`
  and `S` as above, the integrand `u ↦ φ(χ(u)) |D_{γ₀}(u)| SO_u(f)` of the right-hand side
  (extended by `0` off `U`) is integrable on `U` with respect to `μ₀`. The statement
  `UnitaryStableWeylIntegrationStatement` is obtained from it by forgetting these three
  properties.

This local Weyl integration formula for the stable classes near a regular point is derived in the
Library. Near `γ₀` the integral over `G` splits over the slices through representatives of the
conjugacy classes in the stable class of `γ₀`. On each slice it is computed by the local
conjugation pushforward formula `IsExpLieAlgebra.exists_conjOrbitMap_pushforward` (module
`Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward`), and the results are summed
over the slices. The orbital integrals over the quotients `H_δ \ G` and their sum over the
conjugacy classes in a stable class follow Shelstad (*Orbital integrals, endoscopic groups and
L-indistinguishability for real groups*, 1983, §2.3 and Definition 2.4.2, pp. 2.3–2.5).

## Lemmas

Algebra and Jacobians:

- `commute_units_conj`, `commute_of_commute_commutator`: conjugation by a unit preserves
  commutation; at a regular point `u`, if the commutator `[u, X]` commutes with `u`, then `X`
  commutes with `u`.
- `weylDenominator_ne_zero_of_isRegularPoint`: for regular `γ` and regular `u ∈ H_γ`,
  `D_γ(u) ≠ 0`.
- `isAbelianLieSubgroup_pointCentralizer`: for regular `γ`, `H_γ` is a commutative closed
  subgroup with Lie algebra `𝔤_γ` in the sense of `IsExpLieAlgebra.IsAbelianLieSubgroup`.

Orbital integrals:

- `orbitalIntegral_eq_integral_conjOrbitMap`: if `δ` is regular and `H_δ = H_γ`, the orbital
  integral of `f` at `δ` for any orbit measures of density `c` equals
  `∫ f(x⁻¹ δ x) dν(x)` for a compatible quotient measure `ν` on `H_γ \ G` built from a Haar measure of
  density `c` on `H_γ`.
- `map_conjCentralizerEquiv_eq`: for regular `γ` and `δ = a γ a⁻¹`, conjugation by `a`
  (`conjCentralizerEquiv`) carries the Haar measure of density `c` on `H_γ` to the one on `H_δ`.
- `stableOrbitalIntegral_eq_sum_conjOrbitMap`: with representatives `δ_j = y_j γ y_j⁻¹` of the
  stable class of a regular `γ` and their orbit measures `(μ_j, ν_j)`, for every regular
  `u ∈ H_γ`, `SO_u(f) = ∑_j ∫ f(x⁻¹ (y_j u y_j⁻¹) x) dν_j(x)`.

Slices (for regular `γ`, `δ = a γ a⁻¹` regular, and a set `U ⊆ H_γ` of regular points on which
the characteristic polynomials are injective):

- `injOn_conjOrbitMap_slice`: `(H_δ x, w) ↦ x⁻¹ w x` is injective on `H_δ \ G × a U a⁻¹`.
- `disjoint_conjOrbitMap_slice`: for representatives `δ, δ'` of different conjugacy classes, the
  images of the two slices are disjoint.
- `exists_mem_conjOrbitMap_slice`: every point stably conjugate to a point of `U` lies in the
  image of one of the slices.
- `measurableSet_image_of_locally`: in a second-countable space whose open sets are measurable
  (`OpensMeasurableSpace`), the image of an open set under a map that is a measurable embedding
  on an open neighbourhood of each of its points is measurable.
- `measurableSet_image_conjOrbitMap_slice`: the image of a slice `H_δ \ G × V`, `V` open and
  regular, is measurable.

The formula on one slice (for regular `δ`, Haar measure `μH` on `H_δ`, compatible `ν`, and an
open set `V ⊆ H_δ` of regular points on which the conjugation map is injective):

- `map_restrict_conjOrbitMap_slice`: the map `(H_δ x, w) ↦ x⁻¹ w x` carries
  `ν × |D_δ| μH` restricted to `H_δ \ G × V` to `μG` restricted to the image.
- `integral_image_conjOrbitMap_slice`: for `F` integrable on `G`,
  `w ↦ |D_δ(w)| ∫ F(x⁻¹ w x) dν(x)` is integrable on `V` and its integral is the integral of `F`
  over the image of the slice.

Assembly:

- `unitaryWeylJacobian_eq_abs_weylDenominator`: for `u ∈ H_γ`,
  `unitaryWeylJacobian γ u = |D_γ(u)|`.
- `charpolyCoeffs_eq_of_isStablyConjugate`, `continuous_charpolyCoeffs`,
  `IsTestFunction.continuous`, `isConj_conjOrbitMap`: stably conjugate points have the same
  characteristic polynomials; `χ` and test functions are continuous; `x⁻¹ w x` is conjugate to
  `w`.

## Proof of `unitaryStableWeylIntegration_slice` and `unitaryStableWeylIntegration`

The theorem `unitaryStableWeylIntegration` applies `unitaryStableWeylIntegration_slice` and drops
its slice properties and the integrability. In `unitaryStableWeylIntegration_slice`,
`exists_regularSlice` gives the open set `U ∋ γ₀` of regular points of `H_{γ₀}` on which `χ` is
injective, and a neighbourhood `N` of `χ(γ₀)` in coefficient space such that every `g ∈ G` with
`χ(g) ∈ N` is stably conjugate to a point of `U`; these are the two slice properties of the
conclusion. Given `φ`, `f` and `S`,
take the stable class measures `S₀ = S(u₀)` at the point
`u₀ = γ₀` of `U`, its representatives `δ_j = y_j γ₀ y_j⁻¹` (`IsStablyConjugate` is conjugacy in
the units of `A`), `ψ_j = conjCentralizerEquiv` (conjugation by `y_j`, `H_{γ₀} ≃ H_{δ_j}`), and the
sets `T_j = Φ_j(H_{δ_j} \ G × ψ_j(U))` with `Φ_j(H_{δ_j} x, w) = x⁻¹ w x`.

1. `F = f · (φ ∘ χ)` is continuous with compact support, hence integrable, and vanishes off
   `⋃_j T_j`: if `φ(χ(g)) ≠ 0` then `χ(g) ∈ N`, so `g` is stably conjugate to a point of `U` and
   lies in some `T_j` (`exists_mem_conjOrbitMap_slice`).
2. The `T_j` are measurable and pairwise disjoint (`measurableSet_image_conjOrbitMap_slice`,
   `disjoint_conjOrbitMap_slice` with `S₀.distinct`), so `∫_G F = ∑_j ∫_{T_j} F`.
3. For each `j`, `integral_image_conjOrbitMap_slice` (with injectivity from
   `injOn_conjOrbitMap_slice`) writes `∫_{T_j} F` as an integral over `ψ_j(U)` against the Haar
   measure `μ_j` of `S₀`. Since `μ_j = ψ_j(μ₀)` (`map_conjCentralizerEquiv_eq`), this is an
   integral over `U` against `μ₀`. At `u ∈ U`, `|D_{δ_j}(ψ_j u)| = |D_{γ₀}(u)|`
   (`abs_weylDenominator_conj`), which is `unitaryWeylJacobian γ₀ u`, and
   `χ(x⁻¹ ψ_j(u) x) = χ(u)`. So the integrand is
   `φ(χ(u)) |D_{γ₀}(u)| ∫ f(x⁻¹ ψ_j(u) x) dν_j(x)`, and it is integrable on `U`.
4. Exchanging the finite sum with the integral and applying
   `stableOrbitalIntegral_eq_sum_conjOrbitMap` at each `u ∈ U` gives the right-hand side. The
   same pointwise identity shows that the integrand of the right-hand side agrees on `U` with
   the finite sum over `j` of the integrable functions of step 3, which gives the
   integrability in the conclusion.
