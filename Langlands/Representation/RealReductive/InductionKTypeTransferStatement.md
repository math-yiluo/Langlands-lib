# Admissibility and `K`-type bounds pass to normalized induction

`InductionKTypeTransferStatement` takes a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with maximal compact subgroup `K = R.maximalCompact`,
a parabolic pair `P` of `R` with Langlands decomposition `M A N`, a Hilbert
representation `σ` of `M = P.zeroLeviSubgroup` and an exponent
`ν ∈ P.ComplexDual = 𝔞*_ℂ`. The group `M` is itself a linear real reductive group,
`P.zeroLevi`, whose maximal compact subgroup is `K ∩ M` (`ParabolicPair.zeroLevi_maximalCompact`
in `Langlands.Representation.RealReductive.LeviGroup`). The statement has two parts:

1. If `σ` is admissible for `K ∩ M`, then the normalized induced representation
   `P.normalizedInduction σ ν` is admissible for `K`. Admissibility is
   `Langlands.Archimedean.IsAdmissible`: every continuous finite-dimensional matrix
   representation `τ` has a finite-dimensional space of intertwiners
   `Langlands.Archimedean.intertwiners`.
2. For every real `C`, if `σ` satisfies `HasKTypeMultiplicityBound P.zeroLevi σ C`,
   then `P.normalizedInduction σ ν` satisfies `HasKTypeMultiplicityBound R _ C`. The
   predicate `HasKTypeMultiplicityBound`
   (`Langlands.Representation.RealReductive.GlobalCharacterStatement`) says that for
   every continuous irreducible matrix representation `τ` of the maximal compact subgroup,
   the space of intertwiners from `τ` is finite-dimensional, with dimension at most `C dim τ`.

The exponent `ν` is arbitrary and `σ` need not be unitary or irreducible. The
constant `C` is the same for `σ` and for every induced representation.

The Hilbert space of `P.normalizedInduction σ ν` is the completion of the smooth
vectors of the induced picture for the norm `‖F‖² = ∫_K ‖F(k)‖² dk`, realized inside
`L²(K, σ.Space)`, and `G` acts by left translation
(`Langlands.Representation.RealReductive.InducedRepresentation`).

Together with the multiplicity bound for irreducible unitary representations
(`IrreducibleUnitaryMultiplicityStatement`, applied to `P.zeroLevi`), the statement gives
clause (c) of `InductionBasicStatement`.

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), Chapter VIII, §2, Proposition 8.4 and its proof, printed
pp. 207–208. Knapp proves that `U(S, σ, ν)` is admissible for irreducible unitary `σ`.
The proof restricts to `K`: `U(S, σ, ν)|_K = ind_{K ∩ M}^K σ` (8.9), whatever `ν` is.
Frobenius reciprocity then gives
`[U(S, σ, ν)|_K : τ] = Σ_ω n_ω [τ|_{K ∩ M} : ω]`, where `n_ω` is the multiplicity of
the `K ∩ M`-type `ω` in `σ`. Remark (1) on printed p. 208 observes that `n_ω ≤ dim ω` gives
`[U(S, σ, ν)|_K : τ] ≤ dim τ`. The statement keeps only what the argument uses from `σ`:
finiteness of its `K ∩ M`-multiplicities for the first part, and a bound
`n_ω ≤ C dim ω` for the second. Summing the second bound over the `K ∩ M`-types of
`τ|_{K ∩ M}`, whose dimensions add up to `dim τ`, gives `C dim τ`.
