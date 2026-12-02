import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedFunctorOnComplexes

/-!
# The derived counit on complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace Langlands.DerivedCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
  {P : C ⥤ D} {R : D ⥤ C} [P.Additive] [R.Additive] (adj : P ⊣ R)
  {LP : DerivedCategory C ⥤ DerivedCategory D}
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : LP ⊣ R.rightDerivedFunctor)

private lemma counit_aux {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Z Y₁ Y₂ W : 𝒞} {l₁ : X₀ ⟶ X₁}
    {l₂ : X₁ ⟶ X₂} {l₃ : X₂ ⟶ X₃} {e : X₃ ⟶ Z} {e' : X₂ ⟶ Y₁} {q : Y₁ ⟶ Z} {a : X₁ ⟶ Y₂}
    {c : Y₂ ⟶ Y₁} {q' : Y₂ ⟶ W} {m : W ⟶ Z} (s₁ : l₃ ≫ e = e' ≫ q) (s₂ : l₂ ≫ e' = a ≫ c)
    (s₃ : c ≫ q = q' ≫ m) : (l₁ ≫ l₂ ≫ l₃) ≫ e = (l₁ ≫ a ≫ q') ≫ m := by
  simp only [Category.assoc]
  rw [s₁, reassoc_of% s₂, s₃]

/-- **The derived counit on complexes.** With the notation of `unit_app_Q`, if the counit of
`adj' : LP ⊣ R(R)` is compatible with the counit of `adj : P ⊣ R` on the homotopy category, then
on a K-injective complex `J` the counit of `adj'` is the image of the counit of `adj` on
complexes. -/
theorem counit_app_Q
    (hε : ∀ Y : HomotopyCategory D (ComplexShape.up ℤ),
      LP.map (R.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
        α.hom.app ((R.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))
    (J : CochainComplex D ℤ) [J.IsKInjective] :
    LP.map (R.rightDerivedFunctorObjQIso J).inv ≫ adj'.counit.app (DerivedCategory.Q.obj J) =
      (objQIso P LP α ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)).hom ≫
        DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J) := by
  rw [objQIso_hom, rightDerivedFunctorObjQIso_inv, Functor.map_comp, Functor.map_comp]
  have s₁ : LP.map (R.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso D).hom.app J)) ≫
        adj'.counit.app (DerivedCategory.Q.obj J) =
      adj'.counit.app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj J)) ≫
        (DerivedCategory.quotientCompQhIso D).hom.app J :=
    adj'.counit.naturality ((DerivedCategory.quotientCompQhIso D).hom.app J)
  have s₂ : LP.map (R.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj J)) ≫
        adj'.counit.app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj J)) =
      α.hom.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
          ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)) :=
    (hε _).trans (congrArg (fun φ => _ ≫ DerivedCategory.Qh.map φ)
      (Adjunction.mapHomotopyCategory_counit_app_quotient (ComplexShape.up ℤ) adj J))
  have s₃ : DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)) ≫
        (DerivedCategory.quotientCompQhIso D).hom.app J =
      (DerivedCategory.quotientCompQhIso D).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  exact counit_aux s₁ s₂ s₃

end Langlands.DerivedCone
