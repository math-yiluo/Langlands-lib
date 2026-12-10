# Admissibility from a central character

`CentralCharacterAdmissibilityStatement` concerns a linear real reductive group
and a bundled `(𝔤_ℂ, K)`-module `X` that is finitely generated over `U(𝔤_ℂ)`
(`GKModule.IsFinitelyGenerated`). Suppose the centre `Z(𝔤_ℂ)` of the enveloping
algebra acts on `X` through a character `χ`
(`HasSpecifiedInfinitesimalCharacter`). The statement asserts that `X` is then
admissible: every `K`-type occurs with finite multiplicity.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
Corollary 3.4.7, p. 84. The corollary follows from Theorem 3.4.1, pp. 82–84:
for every `K`-type `τ` of a finitely generated `(𝔤_ℂ, K)`-module `X`, the
isotypic component `X(τ)` is finitely generated over `Z_G(𝔤_ℂ)`. Wallach's
hypothesis is that `Z_G(𝔤_ℂ) v` is finite-dimensional for every `v ∈ X`; then
each `X(τ)` is finite-dimensional. `Z_G(𝔤_ℂ)` is the algebra of `Ad(G)`-fixed
elements of `U(𝔤_ℂ)`, which lies in `Z(𝔤_ℂ)` (differentiating the invariance
under `Ad(exp tY)` shows that each such element commutes with `𝔤_ℂ`). Under a
central character `χ` every `z ∈ Z_G(𝔤_ℂ)` acts by the scalar `χ(z)`, so
`Z_G(𝔤_ℂ) v ⊆ ℂ v` has dimension at most one, which is Wallach's hypothesis.
No condition of inner type is needed.

The statement is one of the inputs that the algebraic subrepresentation theorem
`AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` (S5.3a of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md))
is reduced to. An irreducible module is finitely generated, and with this
statement it is admissible.
