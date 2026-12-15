# Proof of the finite expansion of the Whittaker coefficients of the exceptional residues

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansionProof` proves
`KPThetaWhittakerExpansionStatement` from `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion`
as the theorem `kpThetaWhittakerExpansion`. This is the finite expansion of Theorem II.2.2 of Kazhdan
and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119). Let `θ` be the
residue of the Eisenstein series at an exceptional `ω`. Then there is a finite set `S₀` of places
with the following property. For every finite set `S ⊇ S₀` there is a function `c_S`
(`IsKPThetaWhittakerCoefficientAt`) that vanishes off `H̃_𝔸(S)` and satisfies
`c_S(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ c_S(η)` for `h ∈ H̃_{*,𝔸}(S)`. Moreover, for every
`f₀ ∈ 𝓕₀(ω)` and every pure tensor `f ∈ 𝓕_*(ω')` spherical outside `S` with
`f₀ = ∑_t f(σ(t) ·)`, the Whittaker coefficient of `θ f₀` is

  `W(θ f₀) = ∑_η c_S(η) Λ_S(η, f)`.

The sum runs over representatives `η` of the cosets `H̃_{*,𝔸}(S) \ H̃_𝔸(S)`.

## Proof

Apply `kpThetaWhittakerExpansionStatement_of` from `KPThetaWhittakerExpansionReduction`. The three inputs are `kpEisensteinWhittakerPlaceSetExpansion` for the absolute convergence chamber, `kpPlaceSetWhittakerSeparation` for the test sections isolating each coset, and `kpPlaceSetWhittakerHolomorphyStatement` for the Jacquet integrals of flat families.

For each coset, the reduction divides the Whittaker coefficient of the test residue by its nonzero Jacquet integral. It extends these values by the prescribed character and by zero. The chamber expansion applied to the test sections and an arbitrary section gives an identity after multiplication by the product of the test integrals. The identity continues to the strictly decreasing region, which contains zero. The normalized limit then gives the formula above after cancellation of the product at zero.

The analytic input for smooth sections is `kpSmoothWhittakerLimit`. It uses the scalar meromorphic continuation and pointwise exceptional residue in the hypotheses of `KPThetaWhittakerExpansionStatement`, with compact bounds and integration on a fundamental domain. The statement concerns the finite expansion at each sufficiently large `S`. Compatibility across different sets of places is a separate assertion.
