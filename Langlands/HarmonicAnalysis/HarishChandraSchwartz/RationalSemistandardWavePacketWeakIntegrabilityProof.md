# Integrability over the orbit of the weak constant terms of the orbit coefficients

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityProof`.

The theorem `oppositeWeakConstantTermIntegrability` proves
`OppositeWeakConstantTermIntegrabilityStatement` (module
`RationalSemistandardWavePacketWeakIntegralInputs`). For every unit `τ` with `τⁿ → 0`, every
component `t`, every semistandard index `q`, every section `Y` and every point `x` of the
literal Levi `levi q`, the function `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is integrable on the
orbit of `t` for `GlobalSynthesis.componentOrbitMeasure`. Here `μ` is
`GlobalForm.componentDensity`, and `(E^G_P Y_ω)^w_{P̄'}(x)` is
`oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x`. The six
implication premises that the statement places before `τ` (`IsGenericCocharacter i ν`,
`IsClosedSubgroup ρ`, `WeakExpansion.IsSpecialVertexCompact ν hi K`,
`SourceCompactCompatibility`, `SourceLeviQuotientHaar` and
`ComponentSchwartzMembershipStatement`) are not used. The proof uses the maximal-split-torus
hypothesis `hi` and the convergence `τⁿ → 0`.

Notation is as in `RationalSemistandardWavePacketWeakIntegralInputs`. The cocharacter `χ`
presents `q`, `b = χ(τ)` (`presentationPoint (C.presentation q) τ`) and `c = χ⁻¹(τ) = b⁻¹`.
`U'` and `Ū'` are the radicals of `P(χ)` and `P(χ⁻¹)`, and `D = δ_{Ū'}^{1/2}` is
`Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter χ)`. By definition,
`oppositeWeakConstantTerm` is the weak part along the powers of `c` of the constant term
`φ_{P̄'} = Jacquet.dynamicConstantTerm χ⁻¹ τ φ`, evaluated at `x` as a point of the Levi of
`P(χ⁻¹)`.

## Continuity in the orbit parameter

`continuous_oppositeWeakConstantTerm C hi τ hτ t q Y x`: under the maximal-split-torus
hypothesis `hi`, the map `ω ↦ (E^G_P Y_ω)^w_{P̄'}(x)` is continuous on the orbit. The proof
applies `continuous_weakPart_of_unitaryOrbitCoefficient` (module
`ProductInducedOrbitSecondCompression`) to `j(n) = cⁿ`, `F_ω = φ_{ω,P̄'}` with
`φ_ω = E^G_P Y_ω`, the point `x`, `c₀ = D(x)⁻¹` and `c₁ = D(c)⁻¹`. It supplies:

1. *A contraction level.* The quotient `P \ G` is compact
   (`Induction.compactSpace_leftQuotient_of_compact_representatives`), since `G = P K_t` with
   `K_t` the compact of the component. The section `s = (1, x⁻¹) Y` is smooth
   (`productInducedSmoothOrbitRepresentation_isSmooth`), so it is fixed by an open subgroup
   `L` of `G × G`. The opposite Iwahori contraction basis at `b`
   (`Jacquet.hasOppositeIwahoriContractionBasis_cocharPoint`, transported to `levi q` and
   `radical q` by `CocharacterPresentation.levi_eq` and `radical_eq`) gives a compact open
   `H ⊆ K_t` with `H × 1 ⊆ L`, `1 × H ⊆ L` and `IsIwahoriContraction H U' M' Ū' b`. So `s`
   is fixed by `H` in both factors. The point `b` is central in `levi q`
   (`BruhatTits.DynamicUnipotentContainment.commute_cocharPoint`).
2. *The spectral gap.* `inducedJacquetTemperedExponentBound` (module
   `RationalSemistandardInducedJacquetTemperedExponents`) gives `r₀ < 1` such that every
   central exponent `χ'` of the normalized Jacquet module along `radical q` of
   `I_P^G Ã`, for every member `A` of the unitary orbit, satisfies `|χ'(b)| ≤ 1`, and
   `|χ'(b)| ≤ r₀` if `|χ'(b)| < 1`. Put `θ = max r₀ 0`. Let `ev` be an eigenvalue of the
   compression of `b` on the `H`-fixed vectors of `I_P^G Ã`. If `ev = 0`, then
   `|c₁ ev| = 0 ≤ θ`. Otherwise `I_P^G Ã` is admissible, and
   `Jacquet.exists_centralExponent_of_compression_hasEigenvalue` gives a central exponent
   `χ'` with `χ'(b) = δ_{U'}(b)^{-1/2} ev`. Since `D(c) = δ_{U'}(b)^{1/2}`
   (`oppositeHalfModulus_dynamicCocharPoint`), `|c₁ ev| = |χ'(b)|`, which is `1` or at most
   `θ`.
3. *Right finiteness.* Each `φ_ω` has a constant term along the powers of `c`
   (`hasDynamicConstantTerm_componentCoefficient`, Waldspurger I.6.2), and the constant term
   is right finite.
4. *The values along the ray.* For each `ω` the constant term agrees with `D⁻¹ φ_ω` from an
   `ω`-dependent index `r₁` on: `D(x cⁿ)⁻¹ φ_ω(x cⁿ) = φ_{ω,P̄'}(x cⁿ)` for `n ≥ r₁`. Since
   `cⁿ = b⁻ⁿ` (`coe_dynamicCocharPoint_inverse_pow`) and
   `E^G_P s_ω(y) = E^G_P Y_ω(x y)` (`componentCoefficient_act`), the left side is
   `D(x)⁻¹ D(c)⁻ⁿ E^G_P s_ω(b⁻ⁿ)`. Here `D(x cⁿ) = D(x) D(c)ⁿ`
   (`Jacquet.dynamicHalfModulus_mul`, `dynamicHalfModulus_pow`).

The modular characters are trivial on `G` and given by the radical on the parabolic of `t`
(`ambient_modularCharacter`, `parabolic_modularCharacter`). The unitary coordinates of the
orbit are continuous, and the Levi of `t` has cofinal compact open subgroups
(`compactOpenCofinal_levi`). These are the remaining hypotheses of
`continuous_weakPart_of_unitaryOrbitCoefficient`.

## Proof of the theorem

Fix the six hypotheses, `τ`, `t`, `q`, `Y` and `x`. The orbit is compact
(`SourcePacket.sourceOrbit_compactSpace`), and the density is continuous
(`SourceForm.continuous_orbitDensity`). With `continuous_oppositeWeakConstantTerm`, the
integrand `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is continuous on a compact space, hence bounded.
A bounded continuous function is integrable for the finite measure
`GlobalSynthesis.componentOrbitMeasure`
(`BoundedContinuousFunction.integrable`).

`continuous_oppositeWeakConstantTerm` is elaborated with a raised heartbeat limit
(`set_option maxHeartbeats 4000000 in`).

## Relation to the source

Waldspurger integrates these functions over the orbit in the definition of `X^w` (p. 307) and
in the change of variables (p. 309), in the proof of VI.4.1(ii), without further comment. The
underlying fact is Lemma VI.2.1(ii) (p. 296, proof pp. 297–298). For a semistandard parabolic
`P'`, a point `m'` of its Levi and a smooth section `ψ`, it states that
`ω ↦ (E^G_P ψ_ω)^w_{P'}(m')` is `C^∞` on the orbit. With the continuous density and the
compact orbit, this gives integrability.

The implemented proof shows continuity, which is enough here, by a different route.
Waldspurger writes the weak constant term of a specialized generator as a regular rational
function on `Im X(M)`. Here the values `φ_ω(x b⁻ⁿ)` are matrix coefficients of the
compressions of `(1, b)` on the `H × H`-fixed vectors of the fibers. Their dimensions are
bounded uniformly in `ω`. By Cayley–Hamilton the values satisfy linear recurrences whose roots
are eigenvalues of these compressions (module `WeakPartRecurrence`). The eigenvalues come from
central exponents of the normalized Jacquet modules of the contragredient induced
representations. The non-strict tempered bound on these exponents, with a single `r₀ < 1` for
the whole orbit, gives the uniform spectral gap needed for the continuity of the weak part.

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
Lemma VI.2.1, printed pp. 296–298, and proof of Proposition VI.4.1, printed pp. 307 and 309.
