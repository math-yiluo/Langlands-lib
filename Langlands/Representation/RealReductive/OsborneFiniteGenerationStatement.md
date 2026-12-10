# Osborne's finite generation over the nilradical

`OsborneFiniteGenerationStatement` concerns a linear real reductive group of
inner type, a minimal parabolic pair `P` with nilradical `𝔫`, and a bundled
`(𝔤_ℂ, K)`-module `X`. If `X` is admissible and finitely generated over
`U(𝔤_ℂ)` (`GKModule.IsFinitelyGenerated`), it asserts that `X` is finitely
generated over the enveloping algebra `U(𝔫_ℂ)` of the complexified nilradical
`ParabolicPair.complexNilradical`, acting through the restriction of the Lie
algebra action (`GKModule.IsNilradicalFinitelyGenerated`, defined in
`ComplexNilradical`).

`ParabolicPair.IsMinimal` says that the split part `𝔞` is maximal abelian among
the dagger-fixed vectors of the real Lie algebra. Then `𝔨 ⊕ 𝔞 ⊕ 𝔫` is an
Iwasawa decomposition of `𝔤` for the Cartan involution of the maximal compact
subgroup `K`.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
§3.7, printed pp. 95–97. Proposition 3.7.1 gives a finite-dimensional subspace
`E` of `U(𝔤_ℂ)` with `U(𝔫_ℂ) E Z_G(𝔤_ℂ) U(𝔨_ℂ) = U(𝔤_ℂ)`, and Corollary 3.7.2
(p. 96) is the statement above. Wallach states it for any real reductive group;
the hypothesis of inner type here only restricts the statement. The result is
due to M. S. Osborne.

The statement is one of the inputs that the algebraic subrepresentation theorem
`AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` (S5.3a of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md))
is reduced to. It enters through `CasselmanNilradicalQuotientStatement`, whose
finite-dimensionality half it implies.
