import Langlands.CategoryTheory.DerivedUnitCone
import Langlands.CategoryTheory.DerivedConeTriangleUnit

/-!
# Vertex computations for the cone of a whiskered unit
-/

noncomputable section

universe w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Pretriangulated

namespace Langlands.DerivedCone

open CochainComplex DerivedCategory CategoryTheory.Functor

section RightDerivedUnit

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions C]

/-- The computation units of a right derived functor, natural in the cochain complex. -/
def rightDerivedUnitOnComplexes (R : C ⥤ D) [R.Additive] :
    R.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R.rightDerivedFunctor where
  app := R.rightDerivedFunctorUnitQ
  naturality _ _ f := R.rightDerivedFunctorUnitQ_naturality f

end RightDerivedUnit

private theorem eq_app_of_eq_on_resolutions {C E : Type*} [Category* C] [Abelian C]
    [Category* E] [HasDerivedCategory C] [IsGrothendieckAbelian.{w} C]
    {H : CochainComplex C ℤ ⥤ E} {T : DerivedCategory C ⥤ E} {α β : H ⟶ Q ⋙ T}
    (h : ∀ (I : CochainComplex C ℤ) [I.IsKInjective], α.app I = β.app I)
    (K : CochainComplex C ℤ) : α.app K = β.app K := by
  let r := (toKInjectiveResolution.{w} C).app K
  have : QuasiIso r := (monoQuasiIso_toKInjectiveResolution_app.{w} C K).2
  have : IsIso ((Q ⋙ T).map r) := T.map_isIso (Q.map r)
  exact (cancel_mono ((Q ⋙ T).map r)).1
    ((α.naturality r).symm.trans ((congrArg (_ ≫ ·) (h _)).trans (β.naturality r)))

variable {A G S : Type*} [Category* A] [Category* G] [Category* S]
  [Abelian A] [Abelian G] [Abelian S] [HasDerivedCategory A] [HasDerivedCategory G]
  [HasDerivedCategory S] [HasKInjectiveResolutions G]
  {i : A ⥤ S} {j : A ⥤ G} {r : G ⥤ A} [i.Additive] [j.Additive] [r.Additive] (adj : j ⊣ r)
  {Li : DerivedCategory A ⥤ DerivedCategory S}
  (αi : Qh ⋙ Li ≅ i.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  {Lj : DerivedCategory A ⥤ DerivedCategory G}
  (αj : Qh ⋙ Lj ≅ j.mapHomotopyCategory (.up ℤ) ⋙ Qh)

/-- The cochain computation map for `Lj ⋙ R(r) ⋙ Li`. Its middle factor is the right derived
computation unit of `r` at the image under `j`. -/
def nearbyUnitOnComplexes :
    ((j ⋙ r) ⋙ i).mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ Lj ⋙ r.rightDerivedFunctor ⋙ Li :=
  whiskerLeft ((j ⋙ r).mapHomologicalComplex (.up ℤ)) (objQNatIso i Li αi).inv ≫
    whiskerLeft (j.mapHomologicalComplex (.up ℤ))
      (whiskerRight (rightDerivedUnitOnComplexes r) Li) ≫
    whiskerRight (objQNatIso j Lj αj).inv (r.rightDerivedFunctor ⋙ Li)

theorem nearbyUnitOnComplexes_app (K : CochainComplex A ℤ) :
    (nearbyUnitOnComplexes αi αj).app K =
      (objQIso i Li αi (((j ⋙ r).mapHomologicalComplex (.up ℤ)).obj K)).inv ≫
        Li.map (r.rightDerivedFunctorUnitQ ((j.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        Li.map (r.rightDerivedFunctor.map (objQIso j Lj αj K).inv) := rfl

variable [j.PreservesKInjectiveComplexes] [IsGrothendieckAbelian.{w} A]

private theorem cancel_projection {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {X Y : C} (e : X ≅ Y) {Z : D} (f : P.obj Y ⟶ Z) :
    P.map e.inv ≫ P.map e.hom ≫ f = f := by
  rw [← P.map_comp_assoc, e.inv_hom_id, P.map_id, Category.id_comp]

omit [HasDerivedCategory G] [HasKInjectiveResolutions G] [j.PreservesKInjectiveComplexes] in
/-- The first comparison of the localized whiskered unit cone with the derived cone is the
inverse of the levelwise comparison of `Li`. -/
theorem unitConeUnit_hom₁ (K : CochainComplex A ℤ) :
    ((derivedConeTriangleUnit (whiskeredUnit i adj)).app K).hom₁ ≫
      (unitConeπ₁Iso adj αi).hom.app (Q.obj K) = (objQIso i Li αi K).inv := by
  let α := whiskerRight (derivedConeTriangleUnit (whiskeredUnit i adj)) Triangle.π₁ ≫
    whiskerLeft Q (unitConeπ₁Iso adj αi).hom
  exact eq_app_of_eq_on_resolutions (α := α) (β := (objQNatIso i Li αi).inv)
    (fun I _ => by
      change ((derivedConeTriangleUnit (whiskeredUnit i adj)).app I).hom₁ ≫
        (unitConeπ₁Iso adj αi).hom.app (Q.obj I) = _
      exact (congrArg₂ (fun d c => d.hom₁ ≫ c)
        (derivedConeTriangleUnit_app_of_isKInjective (whiskeredUnit i adj) I)
        (unitConeπ₁Iso_hom_app adj αi I)).trans
          (cancel_projection Triangle.π₁
            ((derivedConeTriangleFac (whiskeredUnit i adj)).app (KInjectives.mk I)) _)) K

/-- The second comparison of the localized whiskered unit cone with the derived cone is the
cochain computation map for `Lj ⋙ R(r) ⋙ Li`. -/
theorem unitConeUnit_hom₂ (K : CochainComplex A ℤ) :
    ((derivedConeTriangleUnit (whiskeredUnit i adj)).app K).hom₂ ≫
      (unitConeπ₂Iso adj αi αj).hom.app (Q.obj K) = (nearbyUnitOnComplexes αi αj).app K := by
  let α := whiskerRight (derivedConeTriangleUnit (whiskeredUnit i adj)) Triangle.π₂ ≫
    whiskerLeft Q (unitConeπ₂Iso adj αi αj).hom
  exact eq_app_of_eq_on_resolutions (α := α) (β := nearbyUnitOnComplexes αi αj)
    (fun I _ => by
      change ((derivedConeTriangleUnit (whiskeredUnit i adj)).app I).hom₂ ≫
        (unitConeπ₂Iso adj αi αj).hom.app (Q.obj I) = _
      refine (congrArg₂ (fun d c => d.hom₂ ≫ c)
        (derivedConeTriangleUnit_app_of_isKInjective (whiskeredUnit i adj) I)
        (unitConeπ₂Iso_hom_app adj αi αj I)).trans ?_
      refine (cancel_projection Triangle.π₂
        ((derivedConeTriangleFac (whiskeredUnit i adj)).app (KInjectives.mk I)) _).trans ?_
      rw [nearbyUnitOnComplexes_app, rightDerivedFunctorUnitQ_eq]
      change _ ≫ Li.map (_ ≫ _) = _
      rw [Li.map_comp]
      rfl) K

end Langlands.DerivedCone
