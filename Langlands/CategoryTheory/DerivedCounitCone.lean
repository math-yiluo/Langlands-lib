import Langlands.CategoryTheory.DerivedCounitOnComplexes
import Langlands.CategoryTheory.DerivedUnitCone

/-! # Mapping cones of derived counits -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasKInjectiveResolutions B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  (adj : L ⊣ R) {L' : DerivedCategory A ⥤ DerivedCategory B}
  (α : DerivedCategory.Qh ⋙ L' ≅ L.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : L' ⊣ R.rightDerivedFunctor)

local notation "Q" => DerivedCategory.Q
local notation "CI" => CochainComplex.KInjectives.ι

private def counitSourceIso (I : CochainComplex B ℤ) [I.IsKInjective] :
    L'.obj (R.rightDerivedFunctor.obj (DerivedCategory.Q.obj I)) ≅
      DerivedCategory.Q.obj (((R ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  L'.mapIso (R.rightDerivedFunctorObjQIso I) ≪≫
    objQIso L L' α ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

private def counitSourceKInjectivesIso :
    (CI ⋙ Q) ⋙ R.rightDerivedFunctor ⋙ L' ≅
      CI ⋙ (R ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
  NatIso.ofComponents
    (fun I => haveI : I.obj.IsKInjective := I.property; counitSourceIso α I.obj)
    (fun {I J} f => by
      have : I.obj.IsKInjective := I.property
      have : J.obj.IsKInjective := J.property
      exact paste₂
        ((L'.map_comp _ _).symm.trans
          ((congrArg L'.map (rightDerivedFunctorObjQIso_hom_naturality R f.hom)).trans
            (L'.map_comp _ _)))
        (objQIso_hom_naturality L L' α ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)))

@[reducible]
private def liftingCounitSource : Localization.Lifting (CI ⋙ Q)
    (CochainComplex.KInjectives.quasiIso B)
    (CI ⋙ (R ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (R.rightDerivedFunctor ⋙ L') := ⟨counitSourceKInjectivesIso α⟩

@[reducible]
private def liftingCounitTarget : Localization.Lifting (CI ⋙ Q)
    (CochainComplex.KInjectives.quasiIso B)
    (CI ⋙ (𝟭 B).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) (𝟭 _) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩

private def counitConeπ₁Iso :
    derivedConeTriangle adj.counit ⋙ Triangle.π₁ ≅ R.rightDerivedFunctor ⋙ L' :=
  letI := liftingCounitSource (R := R) α
  Localization.liftNatIso (CI ⋙ Q) (CochainComplex.KInjectives.quasiIso B)
    (kInjectiveConeTriangle adj.counit ⋙ Triangle.π₁)
    (CI ⋙ (R ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) _ _
    (kInjectiveConeTriangleπ₁Iso adj.counit)

private def counitConeπ₂Iso : derivedConeTriangle adj.counit ⋙ Triangle.π₂ ≅ 𝟭 _ :=
  letI := liftingCounitTarget (B := B)
  Localization.liftNatIso (CI ⋙ Q) (CochainComplex.KInjectives.quasiIso B)
    (kInjectiveConeTriangle adj.counit ⋙ Triangle.π₂)
    (CI ⋙ (𝟭 B).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) _ _
    (kInjectiveConeTriangleπ₂Iso adj.counit)

private theorem counitConeπ₁Iso_hom_app (I : CochainComplex B ℤ) [I.IsKInjective] :
    (counitConeπ₁Iso adj α).hom.app (DerivedCategory.Q.obj I) =
      ((derivedConeTriangleFac adj.counit).hom.app
        (CochainComplex.KInjectives.mk I)).hom₁ ≫ (counitSourceIso α I).inv := by
  let l := liftingCounitSource (R := R) α
  refine (Localization.liftNatTrans_app (CI ⋙ Q) (CochainComplex.KInjectives.quasiIso B)
    _ _ _ _ _ (CochainComplex.KInjectives.mk I)).trans ?_
  change ((derivedConeTriangleFac adj.counit).hom.app
    (CochainComplex.KInjectives.mk I)).hom₁ ≫ 𝟙 _ ≫ (counitSourceIso α I).inv = _
  exact congrArg (_ ≫ ·) (Category.id_comp _)

omit [HasDerivedCategory A] in
private theorem counitConeπ₂Iso_hom_app (I : CochainComplex B ℤ) [I.IsKInjective] :
    (counitConeπ₂Iso adj).hom.app (DerivedCategory.Q.obj I) =
      ((derivedConeTriangleFac adj.counit).hom.app
        (CochainComplex.KInjectives.mk I)).hom₂ := by
  let l := liftingCounitTarget (B := B)
  refine (Localization.liftNatTrans_app (CI ⋙ Q) (CochainComplex.KInjectives.quasiIso B)
    _ _ _ _ _ (CochainComplex.KInjectives.mk I)).trans ?_
  change ((derivedConeTriangleFac adj.counit).hom.app
    (CochainComplex.KInjectives.mk I)).hom₂ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]

variable (hε : ∀ Y : HomotopyCategory B (ComplexShape.up ℤ),
  L'.map (R.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
    α.hom.app ((R.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
      DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))

include hε in
private theorem counitCone_mor₁ :
    Functor.whiskerLeft (derivedConeTriangle adj.counit) Triangle.π₁Toπ₂ ≫
      (counitConeπ₂Iso adj).hom = (counitConeπ₁Iso adj α).hom ≫ adj'.counit := by
  refine natTrans_ext_kInjective fun I _ => ?_
  have h := counit_app_Q adj α adj' hε I
  have hI : (counitSourceIso α I).inv ≫ adj'.counit.app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app I) := by
    change (_ ≫ L'.map (R.rightDerivedFunctorObjQIso I).inv) ≫ _ = _
    rw [Category.assoc, h, Iso.inv_hom_id_assoc]
  exact comp_aux (counitConeπ₁Iso_hom_app adj α I)
    ((counitConeπ₂Iso_hom_app adj I).trans (Category.comp_id _).symm)
    ((derivedConeTriangleFac adj.counit).hom.app (CochainComplex.KInjectives.mk I)).comm₁
    ((Category.comp_id _).trans hI.symm)

/-- The cone of a derived counit computed on K-injective complexes. -/
def counitFunctorialCone : Langlands.CategoryTheory.FunctorialCone adj'.counit :=
  Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor (derivedConeTriangle adj.counit)
    (counitConeπ₁Iso adj α) (counitConeπ₂Iso adj) (counitCone_mor₁ adj α adj' hε)
    (derivedConeTriangle_distinguished _)

end Langlands.DerivedCone
