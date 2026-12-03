import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalar
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalars
import WeilConjectures.SixFunctors.ProEtale.Adic.UnitMatrix
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeValues
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.PadicAlgClRetraction

/-!
# Functions acting on the adic and condensed coefficient units

The comparison from adic sheaves to condensed modules preserves multiplication by
continuous functions into a finite subextension of the coefficient field. It identifies
integral functions with the images of their sections under the inclusion of coefficient rings.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry Opposite
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open CondensedQbarCoefficientRealization
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (E : FiniteIntermediateField ℓ)

set_option maxHeartbeats 2000000 in
private lemma finiteFieldComparisonIso_hom_eq_continuousMapComparison :
    (finiteFieldComparisonIso E ℓ X).hom.hom = continuousMapComparison X E := by
  apply ((upperStarFromPointAdjunction X).homEquiv _ _).injective
  rw [continuousMapComparison, Equiv.apply_symm_apply]
  ext1
  apply NatTrans.ext
  funext S
  ext f
  have h := finiteFieldComparison_test E ℓ X S.unop
    (f : ULift.{u + 1} C(S.unop, E)).down
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private lemma unitHomEval_subfield_comp_condensedRingObjIsoForgetAb_hom (f : C(X, E))
    (x : X) :
    ((Sheaf.unitHomEval (J := Scheme.ProEt.topology X) (Scheme.ProEt.mk (𝟙 X))
      ((subfieldToPadicAlgClSection ℓ X E (subfieldSectionRingHom ℓ X E f)).hom ≫
        (condensedRingObjIsoForgetAb ℓ X).hom)).down.1 x) = (f x : PadicAlgCl ℓ) := by
  have e : (condensedRingObjIsoForgetAb ℓ X).hom =
      (globalCoefficientIso ℓ X).hom.hom ≫ padicAlgClSheafToAdicConstantSheaf X ℓ := rfl
  have h := globalCoefficientIso_fac ℓ X E
  change padicSubfieldRingObjToPadicAlgCl X ℓ E ≫ (globalCoefficientIso ℓ X).hom.hom = _ at h
  have h' : (fieldDiagramIso ℓ X).hom.app E = (finiteFieldComparisonIso E ℓ X).hom.hom := by
    unfold fieldDiagramIso
    rfl
  rw [h', finiteFieldComparisonIso_hom_eq_continuousMapComparison] at h
  let leg : (sheafCompose (Scheme.ProEt.topology X) (forget₂ RingCat.{u + 1} Ab.{u + 1})).obj
      (continuousMapRingSheaf X E) ⟶ padicAlgClSheaf X ℓ := (padicAlgClSheafCocone X ℓ).ι.app E
  have hl : padicSubfieldRingObjToPadicAlgCl X ℓ E ≫ (globalCoefficientIso ℓ X).hom.hom =
      continuousMapComparison X E ≫ leg := h
  rw [subfieldToPadicAlgClSection, Γ.map_hom, e, Category.assoc, ← Category.assoc
    (padicSubfieldRingObjToPadicAlgCl X ℓ E), hl, subfieldSectionRingHom, RingHom.comp_apply,
    Γ.map_hom]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  let U := Scheme.ProEt.mk (𝟙 X)
  have heval := Sheaf.unitHomEval_comp (J := Scheme.ProEt.topology X) U
    ((continuousMapSectionRingHom X E f).hom) (leg ≫ padicAlgClSheafToAdicConstantSheaf X ℓ)
  rw [unitHomEval_continuousMapSectionRingHom] at heval
  refine (congrArg (fun y : ((weilCoefficientsForgetAb ℓ X).obj
    (adicConstantSheaf ℓ X)).obj.obj (op U) ↦ y.down.1 x) heval).trans ?_
  let J := Scheme.ProEt.topology X
  let R := padicSubfieldSheaf X ℓ E.1
  let RAb := (sheafCompose J (forget₂ RingCat.{u + 1} Ab.{u + 1})).obj R
  have hu : (Sheaf.sheafifyRingPresheafIso J R).inv.hom = toSheafify J RAb.obj := by
    change (sheafToPresheaf J Ab.{u + 1}).map
      (inv ((sheafificationAdjunction J Ab.{u + 1}).counit.app RAb)) = _
    rw [Functor.map_inv]
    exact (sheafificationAdjunction J Ab.{u + 1}).inv_counit_map
  have hf : toSheafify J (CondensedQbarScalarConstruction.boundedP ℓ X) ≫
      (padicAlgClSheafToAdicConstantSheaf X ℓ).hom = padicAlgClPresheafToAdicConstantSheaf X ℓ :=
    toSheafify_sheafifyLift J _ _
  unfold leg padicAlgClSheafCocone padicSubfieldSheafToPadicAlgClSheaf
    continuousMapRingSheafToPadicAlgClSheaf Sheaf.sheafComposeToSheafify
  change ((((((Sheaf.sheafifyRingPresheafIso J R).inv.hom ≫ _) ≫
    (padicAlgClSheafToAdicConstantSheaf X ℓ).hom).app (op U))
      (continuousMapRestrictRingHom X E (op U) f)).down.1 x) = _
  rw [hu, Category.assoc, ← toSheafify_naturality_assoc, hf]
  rfl

variable {X}

set_option maxHeartbeats 3000000 in
/-- An endomorphism of the adic coefficient unit that acts by the specified continuous
function with values in `E` acts by the image of the corresponding section of `E_X`
after the comparison with condensed modules. -/
theorem adicUnitEnd_eq_subfieldSection
    (ψ : AdicSheaf.unit ℓ X ⟶ AdicSheaf.unit ℓ X) (f : C(X, E))
    (hψ : ∀ x, (AdicSheaf.unitEndFun ψ).1 x = (f x : PadicAlgCl ℓ)) :
    (adicSheafEquivCondensedModUnitIso ℓ X).inv ≫
        (adicSheafEquivCondensedMod ℓ X).functor.map ψ ≫
        (adicSheafEquivCondensedModUnitIso ℓ X).hom =
      (Mod.regularEndRingHom
        (subfieldToPadicAlgClSection ℓ X E (subfieldSectionRingHom ℓ X E f))).asHom := by
  refine Mod.regular_hom_ext ?_
  rw [Mod.regularEndRingHom_apply, Mod.one_comp_regularLift_regular, Mod.comp_hom', Mod.comp_hom',
    adicSheafEquivCondensedModUnitIso_hom_hom, adicSheafEquivCondensedModUnitIso_inv_hom]
  let p : adicConstantSheaf ℓ X ⟶ adicConstantSheaf ℓ X := ψ.hom
  change (MonObj.one : 𝟙_ _ ⟶ condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) ≫
      (condensedRingObjIsoForgetAb ℓ X).hom ≫ (weilCoefficientsForgetAb ℓ X).map p ≫
      (condensedRingObjIsoForgetAb ℓ X).inv =
    (subfieldToPadicAlgClSection ℓ X E (subfieldSectionRingHom ℓ X E f)).hom
  rw [← cancel_mono (condensedRingObjIsoForgetAb ℓ X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let U := Scheme.ProEt.mk (𝟙 X)
  apply Sheaf.unitHomEval_injective (J := Scheme.ProEt.topology X) (Scheme.ProEt.isTerminalMkId X)
  have h₁ : (MonObj.one : 𝟙_ _ ⟶ condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) =
      (CondensedRing.constRingHom (Profinite.padicAlgClRingObj ℓ)
        (Profinite.PadicAlgCl.constRingHom ℓ) X 1).hom := by
    rw [map_one]
    rfl
  rw [← Category.assoc, h₁]
  have heval := Sheaf.unitHomEval_comp (J := Scheme.ProEt.topology X) U
    (((CondensedRing.constRingHom (Profinite.padicAlgClRingObj ℓ)
      (Profinite.PadicAlgCl.constRingHom ℓ) X 1).hom) ≫ (condensedRingObjIsoForgetAb ℓ X).hom)
    ((weilCoefficientsForgetAb ℓ X).map p)
  rw [unitHomEval_constRingHom_comp_condensedRingObjIsoForgetAb_hom] at heval
  refine heval.trans ?_
  apply ULift.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  refine (hψ x).trans ?_
  exact (unitHomEval_subfield_comp_condensedRingObjIsoForgetAb_hom ℓ X E f x).symm


variable {P : Scheme.{u}}

/-- The condensed inclusion of the integers of a finite subextension into `ℚ̄_ℓ`. -/
noncomputable abbrev integersToPadicAlgCl :
    Profinite.padicIntegersRingObj.{u} ℓ E.1 ⟶ Profinite.padicAlgClRingObj.{u} ℓ :=
  padicIntegersRingObjToContinuousMapRingObj ℓ E ≫ Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E

instance : Mono (integersToPadicAlgCl.{u} ℓ E) := by
  have : Mono (Profinite.padicSubfieldRingObjToPadicAlgCl.{u} ℓ E) :=
    mono_of_mono_fac (Profinite.padicSubfieldRingObjToPadicAlgCl_comp_padicAlgClRetraction ℓ E)
  infer_instance

set_option maxHeartbeats 600000 in
/-- The inclusion into the algebraic closure sends an integral function to the same
function viewed over the finite subextension and then over `ℚ̄_ℓ`. -/
theorem Γ_map_integersToPadicAlgCl (f : C(P, integers ℓ E.1)) :
    Γ.map (coefficientMap (integersToPadicAlgCl ℓ E) P)
        (continuousMapCoefficientSectionRingHom P (integers ℓ E.1) f) =
      subfieldToPadicAlgClSection ℓ P E
        (subfieldSectionRingHom ℓ P E
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(integers ℓ E.1, E.1)).comp f)) := by
  let s : Γ (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) P) :=
    continuousMapCoefficientSectionRingHom P (integers ℓ E.1) f
  change (Γ.map (coefficientMap (integersToPadicAlgCl ℓ E) P)) s = _
  have hcmp : coefficientMap (integersToPadicAlgCl ℓ E) P =
      padicIntegersToPadicSubfield P ℓ E ≫ padicSubfieldRingObjToPadicAlgCl P ℓ E :=
    Functor.map_comp _ _ _
  refine (Γ.map_congr hcmp s).trans ((Γ.map_map _ _ s).symm.trans ?_)
  exact congrArg (subfieldToPadicAlgClSection ℓ P E)
    (Γ_map_padicIntegersToPadicSubfield ℓ E P f)

end Langlands.AlgebraicGeometry
