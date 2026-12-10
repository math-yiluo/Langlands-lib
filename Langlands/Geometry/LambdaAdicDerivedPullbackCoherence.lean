import Langlands.Geometry.LambdaAdicRealizationPullback
import Langlands.Geometry.PullbackComparisonCoherence

/-! # Derived pullback comparisons for the λ-adic realization -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open PullbackFamily

noncomputable local instance (priority := 30000) comparisonDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Modules over the small pro-étale realization of a condensed coefficient ring. -/
noncomputable abbrev CoefficientModules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (ProEtale.condensedRingObj Λ X)

/-- Pullbacks of modules over a condensed coefficient ring, with the package comparison
isomorphisms. -/
noncomputable def condensedPullbackData : Data (CoefficientModules Λ) where
  pull f := (f)^*⟦Λ⟧
  idIso := upperStarId Λ
  compIso f g := upperStarComp Λ f g

/-- Derived pullbacks of modules over a condensed coefficient ring, with the package comparison
isomorphisms. -/
noncomputable def derivedCondensedPullbackData :
    Data (fun X ↦ DerivedCategory (CoefficientModules Λ X)) where
  pull f := L((f)^*⟦Λ⟧)
  idIso := leftDerivedUpperStarId Λ
  compIso f g := leftDerivedUpperStarComp Λ f g

theorem condensedPullbackData_comp_id_left {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : CoefficientModules Λ Y) :
    ((condensedPullbackData Λ).compIso (𝟙 X) g).hom.app M ≫
        ((condensedPullbackData Λ).idIso X).hom.app (((condensedPullbackData Λ).pull g).obj M) =
      eqToHom (congrArg (fun f ↦ ((condensedPullbackData Λ).pull f).obj M) (Category.id_comp g)) := by
  change (upperStarComp Λ (𝟙 X) g).hom.app M ≫
      (upperStarId Λ X).hom.app ((g)^*⟦Λ⟧.obj M) = _
  have h : (upperStarComp Λ (𝟙 X) g).hom.app M ≫
      (upperStarId Λ X).hom.app ((g)^*⟦Λ⟧.obj M) =
        (upperStarCongr Λ (Category.id_comp g)).hom.app M := by
    rw [upperStarComp_id_left]
    simp
  rw [h, upperStarCongr]
  exact eqToHom_app (congrArg (fun f : X ⟶ Y ↦ (f)^*⟦Λ⟧) (Category.id_comp g)) M

theorem derivedCondensedPullbackData_comp_id_left {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : DerivedCategory (CoefficientModules Λ Y)) :
    ((derivedCondensedPullbackData Λ).compIso (𝟙 X) g).hom.app M ≫
        ((derivedCondensedPullbackData Λ).idIso X).hom.app
          (((derivedCondensedPullbackData Λ).pull g).obj M) =
      eqToHom (congrArg
        (fun f ↦ ((derivedCondensedPullbackData Λ).pull f).obj M) (Category.id_comp g)) :=
  leftDerivedUpperStarComp_id_left_app Λ g M

/-- Compare the degree-zero embedding with pullback using exactness of underived pullback. -/
noncomputable def singleComparison :
    Comparison (condensedPullbackData Λ) (derivedCondensedPullbackData Λ)
      (fun X ↦ DerivedCategory.singleFunctor (CoefficientModules Λ X) 0) := fun {_ _} f ↦
  (Functor.singleFunctorCompLeftDerivedFunctorIso (f)^*⟦Λ⟧).hom

/-- The degree-zero comparison is compatible with composite pullbacks. -/
theorem singleComparison_respectsComposition :
    Comparison.RespectsComposition (singleComparison Λ) := by
  intro X Y Z f g M
  let F := (g)^*⟦Λ⟧
  let G := (f)^*⟦Λ⟧
  let H := (f ≫ g)^*⟦Λ⟧
  let e : H ≅ F ⋙ G := upperStarComp Λ f g
  change H.singleFunctorCompLeftDerivedFunctorIso.hom.app M ≫
      (DerivedCategory.singleFunctor _ 0).map (e.hom.app M) =
    (leftDerivedUpperStarComp Λ f g).hom.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      G.leftDerivedFunctor.map (F.singleFunctorCompLeftDerivedFunctorIso.hom.app M) ≫
      G.singleFunctorCompLeftDerivedFunctorIso.hom.app (F.obj M)
  change _ =
    ((Functor.leftDerivedFunctorNatIso H e).hom.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      (Functor.leftDerivedFunctorCompIso F G).hom.app ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
      G.leftDerivedFunctor.map (F.singleFunctorCompLeftDerivedFunctorIso.hom.app M) ≫
      G.singleFunctorCompLeftDerivedFunctorIso.hom.app (F.obj M)
  rw [Category.assoc, Functor.leftDerivedFunctorCompIso_hom_app_singleFunctor_obj]
  exact (Functor.leftDerivedFunctorNatIso_hom_app_singleFunctor_obj H (F ⋙ G) e M).symm

/-- The degree-zero comparison is compatible with identity pullback. -/
theorem singleComparison_respectsIdentity :
    Comparison.RespectsIdentity (singleComparison Λ) :=
  Comparison.respectsIdentity_of_respectsComposition (singleComparison_respectsComposition Λ)
    (fun X M ↦ by
      change Mono ((Functor.singleFunctorCompLeftDerivedFunctorIso (𝟙 X)^*⟦Λ⟧).hom.app M)
      infer_instance)
    (fun X ↦ condensedPullbackData_comp_id_left Λ (𝟙 X))
    (fun X ↦ derivedCondensedPullbackData_comp_id_left Λ (𝟙 X))

variable {Λ}
  {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
  (a : Λ ⟶ Λ') [IsMonHom a]

/-- The derived extension of scalars on each small pro-étale site. -/
noncomputable abbrev derivedCoefficientChange (X : Scheme.{u}) :=
  L(Mod.extendScalars (ProEtale.coefficientMap a X))

/-- Compare pullback of a derived extension of scalars with the extension of a pullback. -/
noncomputable def derivedCoefficientComparison :
    Comparison (derivedCondensedPullbackData Λ) (derivedCondensedPullbackData Λ')
      (derivedCoefficientChange a) := fun {_ _} f ↦ (derivedUpperStarExtendScalarsIso a f).inv

set_option maxHeartbeats 800000 in
/-- The inverse of the derived scalar-extension isomorphism satisfies the composition equation
in the direction of the realization comparison. -/
theorem derivedCoefficientComparison_respectsComposition :
    Comparison.RespectsComposition (derivedCoefficientComparison a) := by
  intro X Y Z f g M
  let E := derivedUpperStarExtendScalarsIso a (f ≫ g)
  let F := derivedUpperStarExtendScalarsIso a f
  let G := derivedUpperStarExtendScalarsIso a g
  let T := derivedCoefficientChange a X
  let Q := L((f)^*⟦Λ'⟧)
  let N := L((g)^*⟦Λ⟧).obj M
  let p := (leftDerivedUpperStarComp Λ f g).hom.app M
  let q := (leftDerivedUpperStarComp Λ' f g).hom.app ((derivedCoefficientChange a Z).obj M)
  have h : E.hom.app M ≫ q = T.map p ≫ F.hom.app N ≫ Q.map (G.hom.app M) :=
    derivedUpperStarExtendScalarsIsoCompCoherence a f g M
  change E.inv.app M ≫ T.map p = q ≫ Q.map (G.inv.app M) ≫ F.inv.app N
  apply (cancel_epi (E.hom.app M)).mp
  rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, h]
  simp only [Category.assoc, ← Q.map_comp_assoc, Iso.hom_inv_id_app]
  change T.map p = T.map p ≫ F.hom.app N ≫
    Q.map (𝟙 ((derivedCoefficientChange a Y).obj N)) ≫ F.inv.app N
  rw [Q.map_id ((derivedCoefficientChange a Y).obj N)]
  exact (calc
    T.map p ≫ F.hom.app N ≫ 𝟙 _ ≫ F.inv.app N =
        T.map p ≫ F.hom.app N ≫ F.inv.app N := by
          rw [Category.id_comp]
    _ = T.map p := by
      rw [F.hom_inv_id_app]
      exact Category.comp_id (T.map p)).symm

/-- Derived scalar extension is compatible with identity pullback. -/
theorem derivedCoefficientComparison_respectsIdentity :
    Comparison.RespectsIdentity (derivedCoefficientComparison a) :=
  Comparison.respectsIdentity_of_respectsComposition
    (derivedCoefficientComparison_respectsComposition a)
    (fun X M ↦ by
      change Mono ((derivedUpperStarExtendScalarsIso a (𝟙 X)).inv.app M)
      infer_instance)
    (fun X ↦ derivedCondensedPullbackData_comp_id_left Λ (𝟙 X))
    (fun X ↦ derivedCondensedPullbackData_comp_id_left Λ' (𝟙 X))

end Langlands.Geometry.LambdaAdicRealization
