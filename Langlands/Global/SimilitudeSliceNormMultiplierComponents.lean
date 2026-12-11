import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.SimilitudeLocalNormMultiplierProduct
import Langlands.Global.SimilitudeSliceWeilFibration

/-! # The real and finite components of the slice norm-multiplier map -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Algebra Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)

local notation "Ai" => InfiniteAdeles ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "eℝ" => (RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv)

/-- The positive real scalar used to compensate the finite absolute value of
an adelic multiplier. -/
def finiteMultiplierNormOneScale (c : Afˣ) : ℝˣ :=
  Units.mk0 (Real.sqrt ((IdeleAbsoluteValue.finiteValue ℚ c : ℝ≥0) : ℝ)⁻¹)
    (Real.sqrt_ne_zero'.2 (inv_pos.mpr (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.finite ℚ c).ne_zero))))

@[simp]
theorem finiteMultiplierNormOneScale_one : finiteMultiplierNormOneScale 1 = 1 := by
  apply Units.ext
  simp [finiteMultiplierNormOneScale]

set_option maxHeartbeats 850000 in
private theorem adelicPointsProductEquiv_slice_lift (g : σ.SlicePoints) :
    σ.adelicPointsProductEquiv b (((σ.characterNormOneSliceEquiv b).symm g).val) =
      (σ.realScalarPoint (finiteMultiplierNormOneScale (Points.multiplier σ Af g.2)) * g.1.val,
        g.2) := by
  let e := σ.characterNormOneSliceEquiv b
  have h (x : characterNormOne ℚ (SchemeModel.groupScheme b σ) (SchemeModel.multiplier b σ)) :
      ((σ.adelicNormOneSliceEquiv).symm (e x)).val = σ.adelicPointsProductEquiv b x.val := by
    change (σ.adelicNormOneSliceEquiv.symm
      (σ.adelicNormOneSliceEquiv ⟨σ.adelicPointsProductEquiv b x.val, _⟩)).val = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hlift := (h (e.symm g)).symm
  rw [ContinuousMulEquiv.apply_symm_apply] at hlift
  exact hlift

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

local notation "D" => AlgebraInvolution.rationalNormMultiplierGroupScheme σ hσ
local notation "χ" => AlgebraInvolution.rationalNormMultiplierCharacter σ hσ
local notation "T" R:max => AlgebraInvolution.rationalNormMultiplierTarget σ hσ R

private def normMultiplierAffineEquiv (S : CommAlgCat ℚ) : (D).affinePoints S ≃* T S := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierAffinePointsEquiv (F := σ.rationalFixedCenter)
    (E := RationalCenter B) (reducedDegree (RationalCenter B) B) S

private def normMultiplierInfiniteRealEquiv : T Ai ≃* T ℝ := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  let e := (eℝ).toAlgEquiv
  let n := reducedDegree (RationalCenter B) B
  refine
    { toFun := σ.rationalNormMultiplierTargetMap hσ e.symm.toAlgHom
      invFun := σ.rationalNormMultiplierTargetMap hσ e.toAlgHom
      left_inv := ?_
      right_inv := ?_
      map_mul' := (σ.rationalNormMultiplierTargetMap hσ e.symm.toAlgHom).map_mul }
  · intro x
    change ((restrictedNormMultiplierTargetMap e.toAlgHom n).comp
        (restrictedNormMultiplierTargetMap e.symm.toAlgHom n)) x = x
    rw [← restrictedNormMultiplierTargetMap_comp,
      show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℚ Ai from
        AlgHom.ext e.apply_symm_apply, restrictedNormMultiplierTargetMap_id]
    rfl
  · intro x
    change ((restrictedNormMultiplierTargetMap e.symm.toAlgHom n).comp
        (restrictedNormMultiplierTargetMap e.toAlgHom n)) x = x
    rw [← restrictedNormMultiplierTargetMap_comp,
      show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ ℝ from
        AlgHom.ext e.symm_apply_apply, restrictedNormMultiplierTargetMap_id]
    rfl

/-- The adelic norm-multiplier target in real and finite coefficient points. -/
def rationalNormMultiplierAdelicProductEquiv :
    AdelicGroupPoints ℚ D ≃* (T ℝ × T Af) := by
  let eI := (σ.normMultiplierAffineEquiv hσ (CommAlgCat.of ℚ Ai)).trans
    (σ.normMultiplierInfiniteRealEquiv hσ)
  let eF := σ.normMultiplierAffineEquiv hσ (CommAlgCat.of ℚ Af)
  exact (AdelicGroupPoints.split ℚ D).toMulEquiv.trans (MulEquiv.prodCongr eI eF)

set_option maxHeartbeats 850000 in
private theorem sliceMapOfCharacter_components
    (ρ : AlgebraInvolution ℚ B) (f : SchemeModel.groupScheme b ρ ⟶ D)
    (hf : f ≫ χ = SchemeModel.multiplier b ρ)
    (pI : ρ.Points ℝ →* T ℝ) (pF : ρ.FiniteAdelicPoints →* T Af)
    (hI : ∀ x : InfiniteAdelicGroupPoints ℚ (SchemeModel.groupScheme b ρ),
      σ.rationalNormMultiplierTargetMap hσ (eℝ).toAlgEquiv.symm.toAlgHom
        (σ.normMultiplierAffineEquiv hσ (CommAlgCat.of ℚ Ai)
          ((SchemeModel.groupScheme b ρ).affinePointsTarget f (CommAlgCat.of ℚ Ai) x)) =
        pI (ρ.pointsMap (eℝ).toAlgEquiv.symm.toAlgHom
          (SchemeModel.affinePointsEquiv b ρ (CommAlgCat.of ℚ Ai) x)))
    (hF : ∀ x : FiniteAdelicGroupPoints ℚ (SchemeModel.groupScheme b ρ),
      σ.normMultiplierAffineEquiv hσ (CommAlgCat.of ℚ Af)
          ((SchemeModel.groupScheme b ρ).affinePointsTarget f (CommAlgCat.of ℚ Af) x) =
        pF (SchemeModel.affinePointsEquiv b ρ (CommAlgCat.of ℚ Af) x))
    (g : ρ.SlicePoints) :
    σ.rationalNormMultiplierAdelicProductEquiv hσ ((ρ.sliceMapOfCharacter b f χ hf) g).val =
      (pI (ρ.realScalarPoint (finiteMultiplierNormOneScale (Points.multiplier ρ Af g.2)) * g.1.val),
        pF g.2) := by
  let G := SchemeModel.groupScheme b ρ
  let x := ((ρ.characterNormOneSliceEquiv b).symm g).val
  let y := AdelicGroupPoints.map ℚ G D f x
  have hval : ((ρ.sliceMapOfCharacter b f χ hf) g).val = y := rfl
  rw [hval]
  have h : ρ.adelicPointsProductEquiv b x =
      (ρ.realScalarPoint (finiteMultiplierNormOneScale (Points.multiplier ρ Af g.2)) * g.1.val,
        g.2) := ρ.adelicPointsProductEquiv_slice_lift b g
  calc
    _ = (pI (ρ.adelicPointsProductEquiv b x).1, pF (ρ.adelicPointsProductEquiv b x).2) := by
      apply Prod.ext
      · change σ.rationalNormMultiplierTargetMap hσ (eℝ).toAlgEquiv.symm.toAlgHom
          (σ.normMultiplierAffineEquiv hσ (CommAlgCat.of ℚ Ai)
            (AdelicGroupPoints.infinite ℚ D y)) = _
        rw [show AdelicGroupPoints.infinite ℚ D y = _ from infinite_map' f x]
        exact hI (AdelicGroupPoints.infinite ℚ G x)
      · change σ.normMultiplierAffineEquiv hσ (CommAlgCat.of ℚ Af)
          (AdelicGroupPoints.finite ℚ D y) = _
        rw [show AdelicGroupPoints.finite ℚ D y = _ from AdelicGroupPoints.finite_map ℚ G f x]
        exact hF (AdelicGroupPoints.finite ℚ G x)
    _ = _ := by rw [h]

set_option maxHeartbeats 850000 in
/-- In the slice coordinates the finite component is unchanged, and the real
component is evaluated after restoring the scalar determined by the finite multiplier. -/
theorem rationalNormMultiplierSliceMap_components (g : σ.SlicePoints) :
    σ.rationalNormMultiplierAdelicProductEquiv hσ ((σ.rationalNormMultiplierSliceMap b hσ) g).val =
      (σ.rationalNormMultiplierMap hσ ℝ
          (σ.realScalarPoint (finiteMultiplierNormOneScale (Points.multiplier σ Af g.2)) * g.1.val),
        σ.rationalNormMultiplierMap hσ Af g.2) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  refine σ.sliceMapOfCharacter_components b hσ σ (σ.rationalNormMultiplierHom b hσ)
    (σ.rationalNormMultiplierHom_comp_character b hσ) _ _ ?_ ?_ g
  · intro x
    exact (congrArg (σ.rationalNormMultiplierTargetMap hσ (eℝ).toAlgEquiv.symm.toAlgHom)
      (restrictedNormMultiplierHom_affinePoints b σ σ.overRationalFixedCenter
        (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) (CommAlgCat.of ℚ Ai) x)).trans
      (σ.rationalNormMultiplierMap_naturality hσ (eℝ).toAlgEquiv.symm.toAlgHom
        (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ Ai) x)).symm
  · intro x
    exact restrictedNormMultiplierHom_affinePoints b σ σ.overRationalFixedCenter
      (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) (CommAlgCat.of ℚ Af) x

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha

set_option maxHeartbeats 850000 in
/-- The twisted slice map uses the same component coordinates on the target. -/
theorem rationalTwistNormMultiplierSliceMap_components (g : (τ).SlicePoints) :
    σ.rationalNormMultiplierAdelicProductEquiv hσ
        ((σ.rationalTwistNormMultiplierSliceMap b hσ a ha) g).val =
      (σ.rationalTwistNormMultiplierMap hσ ℝ a ha
          ((τ).realScalarPoint (finiteMultiplierNormOneScale (Points.multiplier (τ) Af g.2)) *
            g.1.val),
        σ.rationalTwistNormMultiplierMap hσ Af a ha g.2) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  refine σ.sliceMapOfCharacter_components b hσ τ (σ.rationalTwistNormMultiplierHom b hσ a ha)
    (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha) _ _ ?_ ?_ g
  · intro x
    exact (congrArg (σ.rationalNormMultiplierTargetMap hσ (eℝ).toAlgEquiv.symm.toAlgHom)
      (restrictedNormMultiplierHom_affinePoints b τ (σ.overRationalFixedCenter.adjoint a ha)
        (fun _ => rfl) (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))
        (CommAlgCat.of ℚ Ai) x)).trans
      (σ.rationalTwistNormMultiplierMap_naturality hσ a ha (eℝ).toAlgEquiv.symm.toAlgHom
        (SchemeModel.affinePointsEquiv b τ (CommAlgCat.of ℚ Ai) x)).symm
  · intro x
    exact restrictedNormMultiplierHom_affinePoints b τ (σ.overRationalFixedCenter.adjoint a ha)
      (fun _ => rfl) (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))
      (CommAlgCat.of ℚ Af) x

end Langlands.Shimura.AlgebraInvolution
