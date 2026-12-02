# Renard VI.8.6 Example: endomorphisms of the induced universal supercuspidal family

Module `Langlands.Representation.Families.RenardSupercuspidalFamilyEndomorphismProof`,
namespace `Langlands.Renard.AlgebraicFamily`.

This module proves the statement
`Langlands.Renard.AlgebraicFamily.SupercuspidalFamilyEndomorphismStatement`
([RenardSupercuspidalFamilyEndomorphismStatement](RenardSupercuspidalFamilyEndomorphismStatement.md))
at the independent universes `u` (the field) and `v` (the carrier of `σ`), with no added
hypothesis.

## Original source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026, literature ID `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.8.6, the
Example after the Proposition, first paragraph, printed p. 195 / PDF p. 201, in the
notation of the proof of the VI.8.4 Proposition (printed p. 192 / PDF p. 198).

## Statement

Let `k` be a nonarchimedean local field, `G` a connected reductive group over `k` whose
rational points are locally compact and nonarchimedean in the point topology, and
`p : P ⟶ G` a rational parabolic with rational Levi `l : M ⟶ P`, geometric unipotent
radical `r : U ⟶ P` and `IsIso (subgroupMultiplication l r)`. Let `σ` be a smooth
representation of `M(F)` on `W : Type v` with `SmoothRep.of σ hσ` irreducible and
supercuspidal, `ν` the rational norm characters of `M(F)`,
`B = Plancherel.unramifiedRegularFunctions ν` and
`ρB = Plancherel.universalUnramifiedRepresentation ν σ` on `B ⊗[ℂ] W`. Every `B`-linear
endomorphism `φ` of `LeviInduced p l r hp hr hl hmul ρB` commuting with
`leviInducedRepresentation p l r hp hr hl hmul ρB g` for all `g ∈ G(F)` is `f ↦ b • f` for
some `b ∈ B`.

## Proof of `supercuspidalFamilyEndomorphism`

The theorem applies `supercuspidalFamilyEndomorphism_of_genericIrreducibility` to
`genericInducedIrreducibility`, the proof of `GenericInducedIrreducibilityStatement.{u, v}`
(Theorem VI.8.5).
[Generic irreducibility](InducedTwistIrreducibilityProof.md)

The reduction uses Jacquet's theorem
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` to obtain admissibility
of `σ`. The universal family `ρB` is smooth and admissible, and flat by extension of
scalars from `ℂ`. The ring `B` is a finitely generated Noetherian domain. By
`inductionFlat` and `inductionAdmissible` (VI.8.2), the induced family
`V_B = i_P^G(ρ_B)` is flat and admissible over `B`.
[Scalar endomorphism reduction](RenardSupercuspidalFamilyEndomorphismReduction.md)

Theorem VI.8.5 supplies a nonzero polynomial `f` such that `i_P^G(σ ⊗ ψ)` is irreducible
for every unramified character `ψ` in the principal open defined by `f`.
`supercuspidalFamilyFiber` transfers this irreducibility to the fiber of `V_B` at
evaluation at `ψ`. The principal open is dense, so an element of `B` that vanishes at
every such evaluation point is zero. The VI.8.6 Proposition `endomorphismScalar`
applies to `V_B` and these evaluation points to give the scalar `b`.
[Fiber comparison](RenardSupercuspidalFamilyFiberProof.md)
