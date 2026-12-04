# The `R`-term of `I_Q` as a multiple of the `R`-term of the Levi integral

Module `Langlands.Global.AdelicTwistedPairingLeviFactorization`, namespaces
`Langlands.Global.AdelicGroupPoints` and `Langlands.Global.ArthurTruncation`.

## Purpose

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §7,
p.324) evaluates the signed summands `(−1)^{dim 𝔞_Q^G} I_Q(·, ·, τ̂_Q, T, ω)` of `J_1(T, ω)`, for
pairs of constant-term contributions of Eisenstein series, as the unsigned factor
`vol(𝔞_Q^G / L_Q) e^{⟨Λ + ω, T_Q⟩} ∏_{α ∈ Δ_Q} ⟨Λ + ω, α^∨⟩⁻¹` times the compact average over `K`
of the norm-one Levi integral, with `Λ = x + x̄' − 2ρ_Q`. Lapid assumes `T ∈ 𝔞_0^G` (p.318),
and `T_Q` is the projection of `T` to `𝔞_Q`. The modules of the Library derive the corresponding
signed formula for `I_Q` itself, for an arbitrary truncation parameter `T ∈ 𝔞_0` and forms `φ`,
`ψ ∈ 𝒜_Q` on which the split component of `M_Q(𝔸)` acts by the exponents `x`, `x'`:

`I_Q(φ, ψ, τ̂_Q, T, ω) = (−1)^{dim 𝔞_Q^G} vol(𝔞_Q^G / L_Q) e^{ex(T − T_G)}
  ∏_{α ∈ Δ_Q} ex(α^∨)⁻¹ ∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`,

with `ex(H) = ⟨Λ + ω, H_Q⟩` as below and one minus sign from each convergent half-line
integral. For `T ∈ 𝔞_0^G`, `ex(T − T_G) = ⟨Λ + ω, T_Q⟩` is Lapid's exponent. For general `T` the
exponent is taken at `T − T_G`, because a shift of `T` by `b ∈ 𝔞_G` would multiply `e^{ex(T)}`
by `e^{ex(b)}`, which need not be `1`. Here the Levi integral is the
weighted full-Levi version of the norm-one integral: it carries a weight along the split
direction, of integral one under the hypothesis of the factorization. Both sides are sums over
the standard parabolic subgroups `R ⊆ Q`. This module proves the identity for one term and one
`ω` for which the integrals converge: let
`Δ_0^R = SR ⊆ SQ = Δ_0^Q`, and let `ω ∈ 𝔞_{0,ℂ}^*` satisfy `Re ex(α^∨) < 0` for all
`α ∈ Δ_0 ∖ Δ_0^Q`, where `ex(H) = ⟨Λ, H_Q⟩ + ω(H_Q)` is `coneExponent`. If the `R`-term of the
weighted Levi integral converges absolutely, then the `R`-term of `I_Q` converges absolutely
and is `coneFactor` times it, with

`coneFactor = vol · (−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex(T − T_G)} / ∏_α ex(α^∨)`

(module `Langlands.Global.AdelicSplitComponentConeWeight`).

## The method

Let `F` be the integrand of the `R`-term of `I_Q` (`twistedPairingIntegrand`), `Y_G(g) ∈ ℝ^m`
the central coordinates of `g ∈ G(𝔸)` for a basis of `𝔞_G`, `E` the central factor with
`F(z g) = E(y) F(g)` for the central point `z` with coordinates `y`, and `θ` a function on
`ℝ^m` with integral `1`. The function

`Φ(g) = F(g) θ(Y_G(g)) / E(Y_G(g))`

on `R(F) \ G(𝔸)` is integrated in two ways.

1. In the coordinates `G(𝔸) = G(𝔸)¹ × 𝔞_G`: `Φ` is integrable on `R(F) \ G(𝔸)` if and only if
   `F` is integrable on `R(F) \ G(𝔸)¹`, and the integrals are equal
   (`SplitCentreCoordinates.integrable_integral_quotient_iff_normOne_of_central`).
2. In the Iwasawa coordinates `G(𝔸) = U_Q(𝔸) M_Q(𝔸) K`:
   `δ_Q(m)⁻¹ Φ(m k) = Θ(Y(m)) · m^{−(x + x̄')} κ(m, k)` with the cone weight `Θ` and the kernel
   `κ` of the Levi pairing (`inverseModulus_mul_twistedPairingIntegrand_eq`), so that
   `∫ Φ = (∫ Θ) · ∫_{K × (R ∩ M_Q)(F) \ M_Q(𝔸)} β(Y(m)) m^{−(x + x̄')} κ(m, k)` for a weight `β`
   with `∫ β = 1` (`StandardParabolicFamily.integrable_and_integral_quotient_of_levi_weight`).

Finally `∫ Θ = coneFactor · ∫ θ = coneFactor`
(`integrable_and_integral_coneWeight_eq`). The function `θ` is the indicator of the unit cube;
it does not appear in the result. No normalization of Haar measures on the split components
enters: the first step only uses the normalization `dg = dμ₁ · d𝔞_G` of `μ₁`, and the second the
proportionality of weighted integrals on `M_Q(𝔸)`.

## Auxiliary definitions and statements

* `AdelicGroupPoints.measurable_parameterPower_mul_kernel`: for a jointly measurable kernel on
  `G(𝔸) × G(𝔸)`, a parameter `λ` and homomorphisms `l : M → P`, `j : M → G`, the function
  `(k, m) ↦ l(m)^λ κ(j(m), k)` is measurable on `K × M(𝔸)`.
* `leviSplitCoordinates SQ e m`: the coordinates `Y(m) ∈ ℝ^n` of `H_Q(m)` dual to the basis `e`
  of `X^*(Q) ⊗ ℝ`. They are measurable (`measurable_leviSplitCoordinates`) and left invariant
  under `M_Q(𝔸)¹` (`leviSplitCoordinates_mul_left`).
* `leviCentralKernel … x x' g m = m^{−(x + x̄')} κ(m, g)`. It is jointly measurable on
  `K × M_Q(𝔸)` (`measurable_leviCentralKernel`), left invariant under the rational points of
  `M_Q` whose image in `G(𝔸)` lies in `R(F)` (`leviCentralKernel_rational_mul`: rational points
  have norm one, and `leviPairingKernel_rational_mul`), and invariant under the positive points
  of the split component of `M_Q` (`leviCentralKernel_mul_positivePointMap`, from
  `parameterPower_mul_leviPairingKernel_positivePointMap_mul`).
* `leviWeightedIntegrand_eq`: the integrand of the weighted Levi integral, written with the
  two-step map `M_Q(𝔸) → Q(𝔸) → G(𝔸)`, is `β(Y(m))` times `leviCentralKernel`.

## The main statements

* `integrable_and_integral_twistedPairingIntegrand_family`. In the canonical standard
  parabolic family, let `φ`, `ψ` be continuous functions on `U_Q(𝔸) M_Q(F) \ G(𝔸)` with
  `φ(a g) = a^x φ(g)`, `ψ(a g) = a^{x'} ψ(g)` for `a` in the split centre of `M_Q(𝔸)`; let `G`
  have a split component with central coordinates for a basis `b` of `𝔞_G`, `c_r = b_r`; let
  `μ₁` be a Haar measure of `G(𝔸)¹` with `dg = dμ₁ · d𝔞_G` (hypotheses `hs`, `hCc`), `Γ'` a
  discrete subgroup of `G(𝔸)¹` whose elements are the rational points of `R`, `μ_M` a Haar
  measure of `M_Q(𝔸)` compatible with the Haar measure of `G(𝔸)` for the Iwasawa decomposition,
  `Γ_M` a discrete subgroup of `M_Q(F)` whose elements are the rational points of `M_Q` with
  image in `R(F)`, and `β` a measurable function on `ℝ^n` with `∫ β = 1`. If
  `Re ex(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q` and `β(Y(m)) m^{−(x + x̄')} κ(m, k)` is integrable on
  `K × Γ_M \ M_Q(𝔸)`, then `F` is integrable on `Γ' \ G(𝔸)¹` for the quotient of `μ₁` and
  `∫_{Γ' \ G(𝔸)¹} F = coneFactor · ∫_{K × Γ_M \ M_Q(𝔸)} β(Y(m)) m^{−(x + x̄')} κ(m, k)`.

  The proof follows the method above. The hypotheses of the two integration formulas are
  supplied by: the measurability of `F` (`measurable_twistedPairingIntegrand`) and its
  invariance under `R(F)` (`twistedPairingIntegrand_rationalParabolic_mul`) and `U_Q(𝔸)`
  (`twistedPairingIntegrand_familyRadical_mul`); the eigenfunction property
  `twistedPairingIntegrand_centralPoint_mul`; the invariance of the central coordinates under
  `G(𝔸)¹` (`centralCoordinate_normOne_mul`) and under `U_Q(𝔸)`
  (`centralCoordinate_eq_of_height_eq`, `height_familyRadical_mul`); the split component of
  `M_Q` of the family with the coordinates `InducedInnerProductGram.torusCoordinateHomeomorph`
  on its positive points, an additive homeomorphism onto `ℝ^n` that agrees with `Y`; and the
  statements on `leviSplitCoordinates` and `leviCentralKernel` above.
* `integrable_and_integral_twistedPairingIntegrand_of_eq`: the same statement for the standard
  Levi and parabolic subgroups of a set `J` of characters equal to the index set of `Q` in the
  canonical family, with `Γ' = parabolicNormOneSubgroup` (the rational points of `R` in
  `G(𝔸)¹`) and `Γ_M = leviParabolicRationalSubgroup`, and the quotient measures
  `parabolicNormOneQuotientMeasure`, `leviParabolicQuotientMeasure`. It applies to `J = SQ`.
