import Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalars

/-! # Linear evaluation of condensed sections on a geometric field -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory MonObj Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]

/-- A section is the value of the corresponding module map on the unit. -/
def fieldSectionValue (N : PointMod ℓ K) :
    (𝟙_ (PointMod ℓ K) ⟶ N) ≃+ (fieldFiber K ℓ).obj N :=
  (Mod.regularHomAddEquiv N).trans
    (Sheaf.unitHomEvalAddEquiv (Scheme.ProEt.isTerminalMkId (Spec (.of K))) N.X)

lemma fieldSectionValue_comp {M N : PointMod ℓ K} (s : 𝟙_ (PointMod ℓ K) ⟶ M) (f : M ⟶ N) :
    fieldSectionValue ℓ K N (s ≫ f) = (fieldFiber K ℓ).map f (fieldSectionValue ℓ K M s) := by
  change Sheaf.unitHomEval (Scheme.ProEt.mk (𝟙 (Spec (.of K))))
    (η[condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))] ≫ s.hom ≫ f.hom) = _
  rw [← Category.assoc]
  rfl

/-- Pulling the constant `a` from the point gives the vector with
coordinate `a` in the field evaluation of the regular module. -/
lemma fieldSectionValue_scalar (a : PadicAlgCl ℓ) :
    fieldRegularCoordinates K ℓ (fieldSectionValue ℓ K _ (pointUnitEndRingHom ℓ K a).asHom) = a := by
  let X := Spec (.of K)
  let T := Scheme.ProEt.mk (𝟙 X)
  let c := (CondensedRing.constRingHom (Profinite.padicAlgClRingObj ℓ)
    (Profinite.PadicAlgCl.constRingHom ℓ) X a).hom
  let e := CondensedQbarCoefficientRealization.globalCoefficientIso ℓ X
  let d := (Mon.forget _).mapIso (fieldUnitIso K ℓ)
  change fieldRegularCoordinates K ℓ
    (Sheaf.unitHomEval T (η[condensedRingObj (Profinite.padicAlgClRingObj ℓ) X] ≫
      (Mod.regularLift (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) c).hom)) = _
  rw [Mod.one_comp_regularLift_regular]
  change ((boundedPointIso K ℓ).hom.hom
    (d.inv (Sheaf.unitHomEval T (c ≫ e.hom.hom)))).down = _
  rw [unitHomEval_constRingHom_comp_globalCoefficientIso_hom]
  change ((boundedPointIso K ℓ).hom.hom
    (d.inv (d.hom (ULift.up (PadicAlgCl.finiteIntermediateFieldValuedConst ℓ X a))))).down = _
  rw [Iso.hom_inv_id_apply]
  rfl

lemma fieldSectionValue_smul (N : PointMod ℓ K) (a : PadicAlgCl ℓ) (s : 𝟙_ (PointMod ℓ K) ⟶ N) :
    fieldSectionValue ℓ K N ((pointUnitEndRingHom ℓ K a).asHom ≫ s) =
      a • fieldSectionValue ℓ K N s := by
  have h : fieldSectionValue ℓ K _ (pointUnitEndRingHom ℓ K a).asHom =
      a • fieldSectionValue ℓ K _ (𝟙 (𝟙_ (PointMod ℓ K))) := by
    apply (fieldRegularCoordinates K ℓ).injective
    have h1 := fieldSectionValue_scalar ℓ K 1
    rw [map_one, End.one_asHom] at h1
    erw [fieldSectionValue_scalar, map_smul, h1, smul_eq_mul, _root_.mul_one]
  rw [fieldSectionValue_comp, h, map_smul, ← fieldSectionValue_comp, Category.id_comp]

/-- The global-section functor over the geometric field agrees linearly
and naturally with evaluation at the terminal pro-étale object. -/
def fieldSectionsIso : pointSections ℓ K ⋙ WeilCoefficients.toModuleCat ℓ ≅ fieldFiber K ℓ :=
  NatIso.ofComponents (fun N =>
    (show (pointSections ℓ K ⋙ WeilCoefficients.toModuleCat ℓ).obj N ≃ₗ[PadicAlgCl ℓ]
        (fieldFiber K ℓ).obj N from
      { fieldSectionValue ℓ K N with map_smul' := fieldSectionValue_smul ℓ K N }).toModuleIso)
    (fun {M N} f => by
      ext s
      exact fieldSectionValue_comp ℓ K s f)

end Langlands.Ngo.Nonstandard
