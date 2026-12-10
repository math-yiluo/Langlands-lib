# Unitarity of normalized parabolic induction

`InductionUnitaryStatement` takes a linear real reductive group
`R : RealReductiveGroup 𝔸 G` of inner type (`RealReductiveGroup.IsInnerType`),
a parabolic pair `P` of `R` with Langlands decomposition `M A N`, a Hilbert
representation `σ` of `M = P.zeroLeviSubgroup` and an exponent
`ν ∈ P.ComplexDual = 𝔞*_ℂ`. If `σ` is unitary (`HilbertRepresentation.IsUnitary`)
and `ν` is imaginary, that is `Re ν(H) = 0` for every `H ∈ 𝔞`, then the normalized
induced representation `P.normalizedInduction σ ν` is unitary: every `g ∈ G` acts
on its Hilbert space preserving the inner product.

The Hilbert space of `P.normalizedInduction σ ν` is the completion of the smooth
vectors of the induced picture, the functions `F : G → σ.Space` with
`F(x m a n) = a^{-(ν + ρ)} σ(m)⁻¹ F(x)`, for the norm `‖F‖² = ∫_K ‖F(k)‖² dk`; `G`
acts by left translation (module `Langlands.Representation.RealReductive.InducedRepresentation`).

The statement is clause (a) of `InductionBasicStatement`
(`Langlands.Representation.RealReductive.InductionBasicStatement`), with the same
hypotheses and conclusion.

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), Chapter VII, §2, property (1), printed pp. 169–170: if `ν` is
imaginary, so that `σ ⊗ exp ν ⊗ 1` is unitary, then each `U(S, σ, ν, g)` is unitary.
Knapp works with a linear connected reductive group and irreducible unitary `σ`;
his proof uses neither connectedness nor irreducibility, only that `G` is
unimodular, that `G = K M A N`, and that the modular function of `M A N` is
`m a n ↦ a^{2ρ}` (up to the choice of orientation), which equals `|a^{ν + ρ}|²`
for imaginary `ν`. For a group of inner type the Library proves the unimodularity
of `G` as `RealReductiveGroup.modularCharacter_eq_one`
(`Langlands.Representation.RealReductive.ZeroGroupHaar`).
