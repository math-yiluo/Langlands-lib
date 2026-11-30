# Constant base change of the strict target trait

Module `Langlands.Correspondence.Laumon.StrictTraitBaseChangeProof`. The theorem
`strictTraitConstantBaseChange` proves `StrictTraitConstantBaseChangeStatement` of the module
`Langlands.Correspondence.Laumon.StrictTraitBaseChange`.

## The statement

`StrictTraitConstantBaseChangeStatement` says that, for a finite field `k` and a finite subfield
`k₁` of the geometric constants containing `k`:

- the constant extension trait `R₁ = R^nr ∩ K₁` satisfies `ConstantExtensionTraitStatement`;
- for every chart `f : X → Spec R`, coefficient sheaf `Λ` and complex `B`, the specialization
  comparison `StrictChartBaseChangeSpecializationStatement` holds for the inclusions
  `R → R₁ → R^nr`;
- for every `σ` in the subgroup of `Gal(Ω_s/K')` fixing `K₁`, the Galois compatibility
  `StrictChartBaseChangeGaloisCompatibility` holds for the same inclusions.

This is the comparison of the nearby-cycles data of `S` and of the extension of the constants
over their common strict henselization (SGA 7 XIII, (1.3.2.1)–(1.3.2.2), p. 94, and
(2.1.3)–(2.1.4), p. 100). It underlies Laumon (1987), (2.5.2), p. 165, where the local Fourier
transforms commute with extension of the constants.

## The proof

The proof is a direct instantiation of three results of the Library:

- the trait clause is `constantExtensionTrait k₁ hk₁ hk` of the module
  `Langlands.Correspondence.Laumon.ConstantExtensionTrait`;
- the specialization clause is `strictChartBaseChangeSpecialization_proof` of the module
  `Langlands.Correspondence.Laumon.StrictTraitBaseChangeSpecialization`, applied with
  `r = constantExtensionMap k₁` (the inclusion `R → R₁`), `ι₀ = endStrictRingHom k`,
  `ι₁ = (constantExtensionRing k₁).subtype` (the inclusion `R₁ → R^nr`) and
  `h = constantExtensionMap_comp k₁` (the equation `ι₁ ∘ r = ι₀`);
- the Galois clause is `strictChartBaseChangeGaloisCompatibility_proof` of the module
  `Langlands.Correspondence.Laumon.StrictTraitBaseChangeGalois`, applied to the same data. Its
  two fixing conditions are `strictRingGalois_comp_endStrictRingHom σ` for `R` and
  `constantExtensionGalois_comp k₁ σ hσ` for `R₁`; the second holds because `σ` fixes `K₁`.

The axioms of `strictTraitConstantBaseChange` are `propext`, `Classical.choice` and
`Quot.sound`.
