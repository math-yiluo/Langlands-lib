import Langlands.Correspondence.Laumon.TraitNearbySectionsHom

/-!
# Naturality of the nearby stalk as morphisms on the geometric generic fibre

The adjoint step `schemeSectionsLift` along `j : Y' ⟶ Y` and its inverse `schemeSectionsCounit`
are natural in the complex on `Y'` (`schemeSectionsLift_comp`, `schemeSectionsCounit_comp`). Hence
the map `genericToNearbyHom` from morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic
fibre to morphisms into the nearby cycles `Ψ(B^nr)`, and its stalk form
`genericToNearbyStalkHom`, are natural in the complex `B` (`genericToNearbyHom_natural`,
`genericToNearbyStalkHom_natural`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Adjoint

variable {Y Y' : Scheme.{u}}

/-- The inverse adjoint step is natural in the complex: composing with `Rj_* g` before the step
is composing with `g` after it. -/
theorem schemeSectionsCounit_comp (j : Y' ⟶ Y) (n : ℤ) {P P' : DΛ[Λ, Y']}
    (v : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) (g : P ⟶ P') :
    schemeSectionsCounit Λ j n (v ≫ R((j)_*⟦Λ⟧).map g) = schemeSectionsCounit Λ j n v ≫ g := by
  rw [schemeSectionsCounit, schemeSectionsCounit, schemeSectionsRestrict_comp, Category.assoc,
    Category.assoc, (derivedUpperStarLowerStarAdjunction Λ j).counit_naturality g]

/-- The adjoint step is natural in the complex: composing with `g` before the step is composing
with `Rj_* g` after it. -/
theorem schemeSectionsLift_comp (j : Y' ⟶ Y) (n : ℤ) {P P' : DΛ[Λ, Y']}
    (w : schemeSectionsUnit Λ Y' n ⟶ P) (g : P ⟶ P') :
    schemeSectionsLift Λ j n (w ≫ g) = schemeSectionsLift Λ j n w ≫ R((j)_*⟦Λ⟧).map g := by
  apply schemeSectionsCounit_injective Λ j n
  rw [schemeSectionsCounit_lift, schemeSectionsCounit_comp, schemeSectionsCounit_lift]

end Adjoint

section Trait

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- `genericToNearbyHom` in terms of the three functors defining the nearby cycles. -/
theorem genericToNearbyHom_comp_eq (n : ℤ) {B B' : DΛ[Λ, X]} (g : B ⟶ B')
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyHom Λ f B' n (w ≫ L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).map
        (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) =
      schemeSectionsRestrict Λ (traitNearbyModel ι f).i n
          (schemeSectionsLift Λ (traitNearbyModel ι f).j n w) ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).map
          (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).map
            (L((strictChartProjection ι f)^*⟦Λ⟧).map g))) := by
  rw [genericToNearbyHom, schemeSectionsLift_comp, schemeSectionsRestrict_comp]

/-- **Naturality of `genericToNearbyHom` in the complex.** For `g : B ⟶ B'`, composing a
morphism on the geometric generic fibre with `Lε^* g^nr` corresponds to composing its image with
the map `Ψ(g^nr)` of nearby cycles. -/
theorem genericToNearbyHom_natural (n : ℤ) {B B' : DΛ[Λ, X]} (g : B ⟶ B')
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyHom Λ f B' n (w ≫ L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).map
        (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) =
      genericToNearbyHom Λ f B n w ≫ ((traitNearbyModel ι f).nearbyCycles Λ).map
        (L((strictChartProjection ι f)^*⟦Λ⟧).map g) :=
  genericToNearbyHom_comp_eq Λ f n g w

/-- **Naturality of `genericToNearbyStalkHom` in the complex.** For `g : B ⟶ B'` and a point
`x` of the special fibre, composing with `Lε^* g^nr` on the geometric generic fibre corresponds
to composing with the stalk map `Lx^* Ψ(g^nr)`. -/
theorem genericToNearbyStalkHom_natural {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ) {B B' : DΛ[Λ, X]} (g : B ⟶ B')
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyStalkHom Λ f B' x n (w ≫ L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).map
        (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) =
      genericToNearbyStalkHom Λ f B x n w ≫ L((x)^*⟦Λ⟧).map
        (((traitNearbyModel ι f).nearbyCycles Λ).map
          (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) := by
  rw [genericToNearbyStalkHom, genericToNearbyStalkHom, genericToNearbyHom_natural,
    schemeSectionsRestrict_comp]

end Trait

end Langlands.Henniart.Laumon
