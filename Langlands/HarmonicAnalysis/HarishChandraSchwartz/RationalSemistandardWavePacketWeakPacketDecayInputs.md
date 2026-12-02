# Inputs for decay of the common-Levi weak-term packet

The two propositions in `RationalSemistandardWavePacketWeakPacketDecayInputs` describe
the expansion and decay used in Waldspurger's estimate VI.3 (5) for a parabolic whose
Levi is the inducing Levi. The notation and height comparison are those of
[`RationalSemistandardWavePacketWeakIntegrabilityInputs`](RationalSemistandardWavePacketWeakIntegrabilityInputs.md).

## Expansion of the weighted weak constant term

`CommonLeviWeakTermExpansionStatement` uses the hypotheses of `CommonLeviConstantTermStatement`.
It takes a unit `τ` with `τⁿ → 0`, a packet component `t`, a semistandard index `q` with
`q.levi = t.1.levi`, and a smooth section `Y`. Write `M = levi q`, let `ω₀` be the chosen
discrete-series representative of `t`, and let `P̄'` be the parabolic opposite to the presentation
of `q`. For the orbit point `ω = χ ⊗ ω₀` represented by the unitary unramified character `χ`,
the identity is

`μ(ω) (E^G_P Y_ω)^w_{P̄'}(x) = ∑ₖ φₖ(θₖ χ) (θₖ χ)(x) cₖ(x)`, for every `χ` and `x ∈ M`.

The left side uses `GlobalForm.componentDensity` and `oppositeWeakConstantTerm` at the
orbit point `discreteSeriesOrbitMap … χ`. The finite family on the right consists of
continuous surjective homomorphisms `θₖ` between the character tori, functions `φₖ`
smooth in the circle coordinates of the chosen model of `q`, and coefficients `cₖ`
given by `coefficientTensorMap` for irreducible representations square integrable
modulo the split centre of `M`. The field and representation carrier have independent
universes.

On p. 304, Proposition V.1.1 and Corollary V.2.3 give an expansion indexed by Weyl elements
`s` carrying the inducing Levi into the target Levi. For equal Levis these elements carry
`M` onto `M` and `M ∩ s·P = M`. Thus the specialized coefficients on the lower group
are coefficients of discrete-series twists `sω₀ ⊗ sχ`. A smooth section is a finite sum
of smooth scalar functions times fixed tensors at a compact-open level. The regular
specializations of the weighted intertwining maps in the formula on p. 304 have the
same form with coefficients smooth on the unitary torus. This gives the scalars `φₖ`,
which include the lower-group density in that formula. The maps of tori `χ ↦ sχ`
give the homomorphisms `θₖ`. The equality uses the normalized weak constant term of
a tempered coefficient as in Lemma III.5.1, specialized along `χ'⁻¹(τ)` for the
presenting cocharacter `χ'` of `q`. For a semistandard parabolic, the source formula
transports by conjugation by a Weyl representative in the special compact.

## Decay of a discrete-series packet on a Levi

`LeviDiscreteSeriesWavePacketDecayStatement` assumes a generic cocharacter, a closed
matrix representation `ρ` of the ambient group, and a special-vertex compact `K`.
It takes any semistandard Levi `M = levi q`, a model `s` carrying the trace of `K`
on `M`, a square-integrable-modulo-split-centre irreducible representation of `M`,
and a coefficient tensor with coefficient `c`. Square integrability is measured against
Haar measure on the Borel σ-algebra of the quotient by the split centre of `M`.
For any finite left-invariant measure
`λ` on the unitary unramified characters of `M`, any function `φ` smooth in the circle
coordinates of the chosen model of `q`, and every real `r`, there is a constant `A` with

`|∫ φ(z) z(x) c(x) dλ(z)| ≤ A Ξ^M(x) (1 + rationalHeight ρ x)⁻ʳ`, for every `x ∈ M`.

The function `Ξ^M` is `s.model.literalXi s.isCompact s.iwasawa`. This is the decay estimate of
Proposition VI.3.1 applied to the group `M` with inducing parabolic `M`. The contribution
of the centre to the height is controlled by Fourier decay (VI.3 (4)), and the height away
from it by the rapid coefficient bound modulo the split centre (Corollary III.1.2).
The scalar function absorbs the packet density. Changing the normalization of a finite
left-invariant measure on the compact torus scales the bound by a constant. The height of `ρ`
is comparable after adding one to the restriction of any height from a closed embedding of
`M` adapted to the compact `M ∩ K`.

## Source

Waldspurger, Proposition V.1.1 (p. 289), Corollary V.2.3 (p. 294), Lemma III.5.1 (p. 269),
Corollary III.1.2 (pp. 263–264), and Proposition VI.3.1 with the Fourier estimate (4) and the weak
expansion on pp. 303–304. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
