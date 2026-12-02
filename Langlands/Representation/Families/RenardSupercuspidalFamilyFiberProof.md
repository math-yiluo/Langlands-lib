# Renard VI.8.6 Example: the fiber step, and the reduction to Theorem VI.8.5 alone

Module `Langlands.Representation.Families.RenardSupercuspidalFamilyFiberProof`,
namespace `Langlands.Renard.AlgebraicFamily`.

This module proves the published statement
`Langlands.Renard.AlgebraicFamily.SupercuspidalFamilyFiberStatement`
([RenardSupercuspidalFamilyEndomorphismReduction](RenardSupercuspidalFamilyEndomorphismReduction.md)),
the fiber step in Renard's proof of the Example after the VI.8.6 Proposition. It also
derives `SupercuspidalFamilyEndomorphismStatement`
([RenardSupercuspidalFamilyEndomorphismStatement](RenardSupercuspidalFamilyEndomorphismStatement.md)),
the Example itself, from Theorem VI.8.5 (`GenericInducedIrreducibilityStatement`) as its
only hypothesis. It does **not** prove `SupercuspidalFamilyEndomorphismStatement`: this
module contains no proof of `GenericInducedIrreducibilityStatement`.

## Original source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026, literature ID `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

- VI.8.6, the Example after the Proposition, first paragraph, printed p. 195 / PDF
  p. 201: the Proposition is applied to `V_B = i_P^G(ρ_B, W_B)`, whose hypotheses hold
  by the generic irreducibility theorem.
- The proof of the VI.8.4 Proposition, printed p. 192 / PDF p. 198: by Corollary VI.8.2
  the specialization of `V_B` at an unramified character `ψ` is `i_P^G(ρ ⊗ ψ)`. The fiber
  step is the consequence that the specialization is irreducible when `i_P^G(ρ ⊗ ψ)` is.
- Theorem VI.2.2, printed p. 140 / PDF p. 146: irreducible supercuspidal representations
  are admissible. The source uses it for the admissibility of `V_B`.

## `supercuspidalFamilyFiber : SupercuspidalFamilyFiberStatement.{u, v}`

The statement, in the notation of `SupercuspidalFamilyEndomorphismStatement`: `k` is a
nonarchimedean local field, `G` a connected reductive group over `k` whose rational
points are locally compact and nonarchimedean in the point topology, `p : P ⟶ G` a
rational parabolic with rational Levi `l : M ⟶ P`, geometric unipotent radical
`r : U ⟶ P` and `IsIso (subgroupMultiplication l r)`; `σ` is a smooth representation of
`M(F)` on `W : Type v`, `ν` the rational norm characters of `M(F)`,
`B = Plancherel.unramifiedRegularFunctions ν` and
`ρB = Plancherel.universalUnramifiedRepresentation ν σ` on `B ⊗[ℂ] W`. For an unramified
character `ψ` and a `ℂ`-algebra map `χ : B →ₐ[ℂ] ℂ` with `χ b = b.val ψ` for all `b`: if
`(leviInductionFunctor p l r hp hr hl hmul).obj` of the twist of `σ` by `ψ` is
irreducible, then the fiber `ℂ ⊗_{B,χ} LeviInduced p l r hp hr hl hmul ρB`, with
`G(F)` acting through `Module.End.baseChangeHom`, is irreducible.

Proof. Introduce the binders of the statement: the field `k` with its instances, the
group `G` and `hG`, the two instances on `G(F)`, the groups `P`, `M`, `U` and the
parabolic data `p l r hp hl hr hmul`. Record the instance `IsAffineHom G.X.hom` from
`hG.isAffineHom`. The remaining goal is then exactly the conclusion of the published
theorem
`isIrreducible_supercuspidalFamilyFiber hG p l r hp hl hr hmul`
([SupercuspidalFamilyFiberIrreducibility](SupercuspidalFamilyFiberIrreducibility.md)):
the same Levi point topology and instances on `M(F)`, the same carrier `W`,
representation `σ`, norm family `ν`, tensor instances, universal family `ρB`, character
`ψ`, point `χ`, irreducibility premise and conclusion, so `exact` closes it.

The cited theorem is where the mathematics lies. It applies
`isIrreducible_baseChange_leviInduced` to the smooth family `ρB` and to
`universalFiberEquiv`, the identification of `ℂ ⊗_{B,χ} (B ⊗ W)` with the twist of `σ`
by `ψ` (Renard VI.8.1 Example). That lemma combines the base change of the induced
family (Renard VI.8.2.2, `exists_leviInducedBaseChangeRepEquiv`) with
`leviInducedComplexEquiv`, the comparison at `B = ℂ` of Renard's Levi normalization in
`LeviInduced` with the full-parabolic half modulus in `leviInductionFunctor`, and
transports irreducibility along the resulting equivariant isomorphism from
`i_P^G(σ ⊗ ψ)` to the fiber.

## `supercuspidalFamilyEndomorphism_of_genericIrreducibility`

Hypothesis `hGen : GenericInducedIrreducibilityStatement.{u, v}`
([RenardGenericIrreducibilityStatements](RenardGenericIrreducibilityStatements.md),
Theorem VI.8.5). Conclusion `SupercuspidalFamilyEndomorphismStatement.{u, v}`.

Proof. The published `supercuspidalFamilyEndomorphism_of_statements` derives the
conclusion from three hypotheses at the universes `{u, v}`. They are supplied by:

- `hGen`;
- `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible`
  (`Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof`), which proves
  `RationalPointsIrreducibleAdmissibleStatement.{u, v}`, Jacquet's theorem that every
  irreducible smooth representation of the rational points of a connected reductive
  group is admissible;
- `supercuspidalFamilyFiber` above.

Inside the published reduction, Jacquet's theorem gives the admissibility of `σ`, hence
of the universal family `ρB` and, by the VI.8.2 Lemma, of the induced family; `hGen`
gives a principal open set of unramified characters at which the induction of the twist
is irreducible; the fiber step turns this into irreducibility of the fibers at the
evaluation points of that set; and the VI.8.6 Proposition `endomorphismScalar` concludes.

## Universes, options and axioms

Both theorems are stated at the independent universes `u` (the field) and `v` (the
carrier of `σ`) of the two statements. The module sets no option. It introduces no
axiom; `supercuspidalFamilyFiber` depends on `propext`, `Classical.choice` and
`Quot.sound` only.
