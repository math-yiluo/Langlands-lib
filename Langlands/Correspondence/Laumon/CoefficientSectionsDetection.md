# Detecting isomorphisms after derived coefficient sections, for finite coefficients

Let `T` be a finite discrete commutative ring and `Λ_Y` the condensed coefficient ring of `T` on
the pro-étale site of a scheme `Y` (`condensedRingObj (Profinite.continuousMapRingObj T) Y`). The
coefficient sections `condensedRingCoefficientSections Λ Y` send a `Λ_Y`-module object `M` to the
morphisms `Hom(Λ_Y, M)` from the regular module, as a module over `Γ Λ`; the ordinary coefficient
complex of the Library is built from its right derived functor.

The module `Langlands.Correspondence.Laumon.CoefficientSectionsDetection` proves
`Langlands.Henniart.Laumon.isIso_condensedRingCoefficientSections_rightDerivedFunctor_map`: a
morphism `φ : W₁ ⟶ W₂` in the derived category of `Λ_Y`-module objects is sent to an isomorphism
by the right derived coefficient sections as soon as, for every `n : ℤ`, post-composition with
`φ⟦n⟧` is bijective on `Hom(Φ⁻¹(T̲)[0], W₁⟦n⟧)`. Here
`Φ = AlgebraicGeometry.ProEtale.finiteCoefficientModEquivalence Y T` is the equivalence between
`Λ_Y`-module objects and sheaves of `T`-modules, and `T̲` is the constant sheaf of the regular
module `T`.

## Proof

The proof applies the two general results of `Langlands.CategoryTheory.RightDerivedSectionsDetection`
to `H = Γ ∘ Φ`, the sections of `Φ(-)` at the terminal object `Y` of the pro-étale site. Its left
adjoint `E = Φ⁻¹ ∘ const` is exact and has `E(T) = Φ⁻¹(T̲)`
(`AlgebraicGeometry.ProEtale.constantSheafCompInverseAdjunction`).

1. `Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_bijective` for the adjunction
   `E ⊣ H` shows that `RH φ` is an isomorphism.
2. `Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_forget₂Iso` transfers this to the
   coefficient sections `G`, given an isomorphism of their underlying functors to abelian groups
   `G ⋙ forget₂ ≅ H ⋙ forget₂`. This isomorphism is built in the proof as the composite of
   - the identity in each component, `G ⋙ forget₂ ≅ Hom(Λ_Y, -)`: the coefficient sections are
     `preadditiveCoyonedaObj` followed by a restriction of scalars, which does not change the
     underlying abelian group;
   - `Hom(Λ_Y, -) ≅ Hom(Φ⁻¹(T̲), -)`, induced by the isomorphism
     `AlgebraicGeometry.ProEtale.regularIsoInverseConstant` between the regular module and
     `Φ⁻¹(T̲)`;
   - the adjunction isomorphism `Hom(E(T), -) ≅ Hom(T, H(-))` (`Adjunction.preadditiveCoyonedaObjIso`);
   - `Hom(T, -) ≅ forget₂` on `T`-modules (`ModuleCat.preadditiveCoyonedaObjSelfIso`).

The module imports `Langlands.Correspondence.Laumon.NearbyCycles` and uses the same instance
settings (the instance `HasDerivedCategory.ofIsGrothendieckAbelian` at high priority and the two
regular monoidal instances removed), so that its statement is elaborated with the same instances
as the nearby-cycles constructions it is applied to.
