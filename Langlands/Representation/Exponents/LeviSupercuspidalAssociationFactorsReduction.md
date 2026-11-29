# Associated cuspidal data: reduction of equal Jordan–Hölder factors to one Levi

This module proves a conditional step of the implication (i) ⇒ (iii) of the Theorem of
Renard 2026, VI.5.4 (printed pp.173–175 / PDF pp.179–181, source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).

`LeviSupercuspidalSameLeviFactorsStatement` is an internal proposition: for two actual
rational parabolics `P = MN` and `P' = MN'` of `G` with the same Levi embedding
(`l' ≫ p' = l ≫ p`) and an irreducible representation `ρ` of `M(k)` whose normalized
Jacquet modules vanish along every proper actual parabolic of `M`, the inductions
`i_P ρ` and `i_{P'} ρ` have the same Jordan–Hölder factors with multiplicities
(`HaveSameJordanHolderFactors` of the underlying representations). Binders, topologies and
universes are those of `LeviSupercuspidalInductionAssociationStatement`. Renard proves this
case through the maximal-Levi case and the factorization of Weyl elements. This module does
not prove it; `leviSupercuspidalSameLeviFactors_of_inputs` (module
`LeviSupercuspidalSameLeviFactorsProof`) derives it from the premises listed there.

`leviSupercuspidalAssociationFactors_of_sameLevi` derives the general implication
(i) ⇒ (iii), `LeviSupercuspidalAssociationFactorsStatement`, from it. Given an
association `φ : M ≅ M'` at `g` with coefficient equivalence `T : ρ ≃ₗ[ℂ] ρ'`, the parabolic
`p' ≫ Int(g⁻¹)` with Levi map `φ.hom ≫ l'` has Levi embedding exactly `l ≫ p`.
`leviInductionConjugateIso` identifies `i_{P'} ρ'` with induction from this parabolic of
`ρ' ∘ φ`. `T` is an equivariant equivalence `ρ ≃ ρ' ∘ φ`, and
`leviInductionEquivOfEquiv` transports it through induction with coefficients `ρ` and
`ρ' ∘ φ`. [Induction transport](../LanglandsClassification/RegularOppositeLanglandsHead.md)

The published `haveSameJordanHolderFactors_transport` moves the same-Levi conclusion along
these equivalences.
