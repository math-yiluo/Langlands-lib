# Detecting isomorphisms after a right derived sections functor

The module `Langlands.CategoryTheory.RightDerivedSectionsDetection` gives a criterion for a
morphism of the derived category to become an isomorphism after a right derived functor `RH`,
when `H : A ⥤ ModuleCat R` has an exact left adjoint.

Let `A` be an abelian category with K-injective resolutions, `R` a ring and `E ⊣ H` an adjunction
with `E : ModuleCat R ⥤ A` additive and exact. Put `P = E(R)`. Since `E` is exact, the derived
adjunction `D(E) ⊣ RH` exists (`CategoryTheory.Adjunction.mapDerivedCategoryRightDerivedAdjunction`
in weil-conjectures), and `R` is a projective `R`-module, so morphisms `R[0] ⟶ Y⟦n⟧` in
`D(ModuleCat R)` compute `Hⁿ(Y)`. Hence `Hⁿ(RH W) ≅ Hom(P[0], W⟦n⟧)`.

## Declarations

- `Langlands.CategoryTheory.shiftFunctorCompPreadditiveCoyonedaSingleLeftAdjointIso E H adj n`:
  the natural isomorphism of functors `D(A) ⥤ AddCommGrp`
  `Hom(E(R)[0], (-)⟦n⟧) ≅ forget(Hⁿ(RH(-)))`.
- `Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_bijective`: for `φ : W₁ ⟶ W₂` in
  `D(A)`, if for every `n : ℤ` post-composition with `φ⟦n⟧` is bijective on
  `Hom(E(R)[0], W₁⟦n⟧)`, then `RH φ` is an isomorphism.
- `Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_forget₂Iso`: let
  `H : A ⥤ ModuleCat R` and `G : A ⥤ ModuleCat R'` be additive functors with
  `G ⋙ forget₂ ≅ H ⋙ forget₂` (forgetful functors to abelian groups). If `RH φ` is an
  isomorphism, so is `RG φ`.

## Proofs

The isomorphism is the composite of
- `Hom(E(R)[0], W⟦n⟧) ≅ Hom(D(E)(R[0]), W⟦n⟧)` (`Functor.mapDerivedCategorySingleFunctor`);
- the derived adjunction `Hom(D(E)(R[0]), W⟦n⟧) ≅ Hom(R[0], RH(W⟦n⟧))`
  (`Adjunction.preadditiveCoyonedaObjIso`);
- the shift compatibility `RH(W⟦n⟧) ≅ (RH W)⟦n⟧` (`commShiftIso` of the right derived functor);
- `Hom(R[0], Y⟦n⟧) ≅ Hom(R, Hⁿ(Y))` for the projective module `R`
  (`DerivedCategory.shiftFunctorCompPreadditiveCoyonedaObjSingleFunctorZeroIso`);
- `Hom(R, M) ≅ M` (`ModuleCat.preadditiveCoyonedaObjSelfIso`).

For the detection criterion, `RH φ` is an isomorphism once every `Hⁿ(RH φ)` is
(`DerivedCategory.isIso_iff`). The map induced by `φ` on `Hom(E(R)[0], (-)⟦n⟧)` is bijective by
hypothesis, so it is an isomorphism of abelian groups (`ConcreteCategory.isIso_iff_bijective`).
By naturality of the isomorphism above (`NatIso.isIso_map_iff`), `forget(Hⁿ(RH φ))` is an
isomorphism, and the forgetful functor from modules reflects isomorphisms.

For the transfer, the forgetful functor `ModuleCat R ⥤ AddCommGrp` is exact, so
`R(H ⋙ forget₂) ≅ RH ⋙ D(forget₂)` (`Functor.rightDerivedFunctorCompMapDerivedCategoryIso`), and
similarly for `G`. The isomorphism `G ⋙ forget₂ ≅ H ⋙ forget₂` induces
`R(G ⋙ forget₂) ≅ R(H ⋙ forget₂)` (`Functor.rightDerivedFunctorNatIso`). Hence
`D(forget₂)(RG φ)` is an isomorphism, and `D(forget₂)` reflects isomorphisms because `forget₂` is
exact and faithful (`Functor.reflectsIsomorphisms_mapDerivedCategory_of_faithful`).
