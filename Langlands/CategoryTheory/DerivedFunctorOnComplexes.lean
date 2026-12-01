import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedConeTriangle
import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction

/-!
# Derived functors and derived units on complexes

For a functor `LP` between derived categories with an isomorphism `Qh ⋙ LP ≅ P ⋙ Qh` on the
homotopy category, `objQIso` is the isomorphism `LP (Q K) ≅ Q (P K)` on a complex `K`, natural in
`K`. For an adjunction `P ⊣ R` and an adjunction `LP ⊣ R(R)` whose unit is compatible with it on
the homotopy category, `unit_app_Q` computes the derived unit on a complex `K` with `P K`
K-injective: it is the image of the unit on complexes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace Langlands.DerivedCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

section ObjQIso

variable (P : C ⥤ D) [P.Additive] (LP : DerivedCategory C ⥤ DerivedCategory D)
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

/-- For a functor `LP` on derived categories with an isomorphism `α : Qh ⋙ LP ≅ P ⋙ Qh` on the
homotopy category, the isomorphism `LP (Q K) ≅ Q (P K)` for a complex `K`. -/
def objQIso (K : CochainComplex C ℤ) :
    LP.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  LP.mapIso ((DerivedCategory.quotientCompQhIso C).app K).symm ≪≫
    α.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≪≫
    (DerivedCategory.quotientCompQhIso D).app ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)

theorem objQIso_hom (K : CochainComplex C ℤ) :
    (objQIso P LP α K).hom =
      LP.map ((DerivedCategory.quotientCompQhIso C).inv.app K) ≫
        α.hom.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.quotientCompQhIso D).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  rfl

/-- `objQIso` is natural in the complex. -/
theorem objQIso_hom_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    LP.map (DerivedCategory.Q.map f) ≫ (objQIso P LP α L).hom =
      (objQIso P LP α K).hom ≫
        DerivedCategory.Q.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  rw [objQIso_hom, objQIso_hom]
  have h₁ : LP.map (DerivedCategory.Q.map f) ≫
        LP.map ((DerivedCategory.quotientCompQhIso C).inv.app L) =
      LP.map ((DerivedCategory.quotientCompQhIso C).inv.app K) ≫
        LP.map (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)) :=
    (LP.map_comp _ _).symm.trans
      ((congrArg LP.map ((DerivedCategory.quotientCompQhIso C).inv.naturality f)).trans
        (LP.map_comp _ _))
  have h₂ : LP.map (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)) ≫
        α.hom.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L) =
      α.hom.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :=
    α.hom.naturality ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)
  have h₃ : DerivedCategory.Qh.map ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        (DerivedCategory.quotientCompQhIso D).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) =
      (DerivedCategory.quotientCompQhIso D).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  exact paste₃ h₁ h₂ h₃

/-- The isomorphisms `objQIso` as a natural isomorphism `Q ⋙ LP ≅ P ⋙ Q` on complexes. -/
def objQNatIso :
    DerivedCategory.Q ⋙ LP ≅ P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun K => objQIso P LP α K) (fun f => objQIso_hom_naturality P LP α f)

end ObjQIso

section Unit

variable [HasKInjectiveResolutions D] {P : C ⥤ D} {R : D ⥤ C} [P.Additive] [R.Additive]
  (adj : P ⊣ R) {LP : DerivedCategory C ⥤ DerivedCategory D}
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : LP ⊣ R.rightDerivedFunctor)

private lemma unit_aux {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Z : 𝒞} {u : X₀ ⟶ X₁}
    {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {t : X₃ ⟶ Z} {c : X₀ ⟶ Y₀} {u' : Y₀ ⟶ X₂} {d : Y₀ ⟶ Y₁}
    {e : Y₁ ⟶ X₃} {m : X₀ ⟶ Y₂} {c' : Y₂ ⟶ Y₁} (s₁ : u ≫ a = c ≫ u') (s₂ : u' ≫ b = d ≫ e)
    (s₄ : m ≫ c' = c ≫ d) : u ≫ (a ≫ b ≫ t) = m ≫ c' ≫ e ≫ t := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₄]

/-- **The derived unit on complexes.** Let `adj : P ⊣ R` be an adjunction of additive functors,
`LP` a functor on derived categories with `α : Qh ⋙ LP ≅ P ⋙ Qh`, and `adj' : LP ⊣ R(R)` an
adjunction whose unit is compatible with the unit of `adj` on the homotopy category (as the unit
of a derived adjunction is). Then, on a complex `K` whose image `P K` is K-injective, the unit of
`adj'` is the image of the unit of `adj` on complexes. -/
theorem unit_app_Q
    (hη : ∀ X : HomotopyCategory C (ComplexShape.up ℤ),
      adj'.unit.app (DerivedCategory.Qh.obj X) ≫ R.rightDerivedFunctor.map (α.hom.app X) =
        DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app X) ≫
          R.rightDerivedFunctorUnit.app ((P.mapHomotopyCategory (ComplexShape.up ℤ)).obj X))
    (K : CochainComplex C ℤ)
    [CochainComplex.IsKInjective ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)] :
    adj'.unit.app (DerivedCategory.Q.obj K) ≫
        R.rightDerivedFunctor.map (objQIso P LP α K).hom =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) ≫
        (R.rightDerivedFunctorObjQIso
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).inv := by
  rw [objQIso_hom, rightDerivedFunctorObjQIso_inv, Functor.map_comp, Functor.map_comp]
  have s₁ : adj'.unit.app (DerivedCategory.Q.obj K) ≫
        R.rightDerivedFunctor.map (LP.map ((DerivedCategory.quotientCompQhIso C).inv.app K)) =
      (DerivedCategory.quotientCompQhIso C).inv.app K ≫
        adj'.unit.app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) :=
    (adj'.unit.naturality ((DerivedCategory.quotientCompQhIso C).inv.app K)).symm
  have s₂ : adj'.unit.app (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) ≫
        R.rightDerivedFunctor.map
          (α.hom.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K)) ≫
        R.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    (hη _).trans (congrArg (fun φ => DerivedCategory.Qh.map φ ≫ _)
      (Adjunction.mapHomotopyCategory_unit_app_quotient (ComplexShape.up ℤ) adj K))
  have s₄ : DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) ≫
        (DerivedCategory.quotientCompQhIso C).inv.app
          ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) =
      (DerivedCategory.quotientCompQhIso C).inv.app K ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K)) :=
    (DerivedCategory.quotientCompQhIso C).inv.naturality _
  exact unit_aux s₁ s₂ s₄

end Unit

end Langlands.DerivedCone
