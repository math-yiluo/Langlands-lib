import Langlands.Global.IdeleAbsoluteValue
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # The real similitude slice and the adelic norm-one group -/

noncomputable section

open Langlands.Global Set
open scoped NNReal TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "Af" => FiniteAdeles ℚ
local notation "G" => (σ.Points ℝ × σ.FiniteAdelicPoints)
local notation "μR" => Points.multiplier σ ℝ
local notation "μF" => Points.multiplier σ Af
local notation "aF" => fun g : σ.FiniteAdelicPoints =>
  ((IdeleAbsoluteValue.finiteValue ℚ (μF g) : ℝ≥0) : ℝ)

private theorem finiteAbs_pos (g : σ.FiniteAdelicPoints) : 0 < aF g :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.finite ℚ (μF g)).ne_zero)

/-- The product of the real and finite absolute values of the similitude multiplier. -/
def adelicMultiplierNorm : G →* ℝ where
  toFun p := |(μR p.1 : ℝ)| * aF p.2
  map_one' := by
    change |(μR 1 : ℝ)| * aF 1 = 1
    simp only [_root_.map_one, Units.val_one, abs_one, NNReal.coe_one, mul_one]
  map_mul' p q := by
    change |(μR (p.1 * q.1) : ℝ)| * aF (p.2 * q.2) =
      (|(μR p.1 : ℝ)| * aF p.2) * (|(μR q.1 : ℝ)| * aF q.2)
    simp only [_root_.map_mul, Units.val_mul, abs_mul, NNReal.coe_mul]
    ring

/-- Adelic points whose multiplier has total absolute value one. -/
def adelicNormOne : Subgroup G := σ.adelicMultiplierNorm.toHomUnits.ker

theorem mem_adelicNormOne {p : G} :
    p ∈ σ.adelicNormOne ↔ |(μR p.1 : ℝ)| * aF p.2 = 1 :=
  Iff.intro (fun h => congrArg Units.val h) (fun h => by
    change σ.adelicMultiplierNorm.toHomUnits p = 1
    apply Units.ext
    exact h)

theorem diagonal_mem_adelicNormOne (x : σ.similitudes) :
    (σ.diagonalPoints ℝ x, σ.finiteAdelicDiagonal x) ∈ σ.adelicNormOne := by
  let q := σ.multiplier x
  have hF : aF (σ.finiteAdelicDiagonal x) = |((q : ℚ) : ℝ)|⁻¹ := by
    change ((IdeleAbsoluteValue.finiteValue ℚ (μF (σ.finiteAdelicDiagonal x)) : ℝ≥0) : ℝ) =
      |((q : ℚ) : ℝ)|⁻¹
    rw [IdeleAbsoluteValue.finiteValue_eq_norm]
    change ‖algebraMap ℚ Af (q : ℚ)‖ = _
    rw [NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm q.ne_zero, Algebra.norm_self]
    push_cast
    rfl
  rw [σ.mem_adelicNormOne, hF]
  change |((q : ℚ) : ℝ)| * |((q : ℚ) : ℝ)|⁻¹ = 1
  exact mul_inv_cancel₀ (abs_ne_zero.mpr (by exact_mod_cast q.ne_zero))

private theorem abs_multiplier_eq_one (g : σ.realSlice) : |(μR g.val : ℝ)| = 1 := by
  have hs : (μR g.val) ^ 2 = 1 := g.property
  have h := congrArg (fun u : ℝˣ => (u : ℝ)) hs
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h
  rcases sq_eq_one_iff.mp h with h | h <;> simp [h]

private theorem continuous_finiteAbs : Continuous aF :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp
    ((IdeleAbsoluteValue.finite ℚ).continuous.comp (Points.continuous_multiplier σ Af)))

theorem continuous_adelicMultiplierNorm : Continuous σ.adelicMultiplierNorm :=
  ((Units.continuous_val.comp (Points.continuous_multiplier σ ℝ)).comp
    continuous_fst).abs.mul ((σ.continuous_finiteAbs).comp continuous_snd)

theorem isClosed_adelicNormOne : IsClosed (σ.adelicNormOne : Set G) := by
  have h : (σ.adelicNormOne : Set G) = σ.adelicMultiplierNorm ⁻¹' {1} :=
    Set.ext fun _ => σ.mem_adelicNormOne
  rw [h]
  exact isClosed_singleton.preimage σ.continuous_adelicMultiplierNorm

theorem isClosed_realSlice : IsClosed (σ.realSlice : Set (σ.Points ℝ)) :=
  isClosed_eq ((Points.continuous_multiplier σ ℝ).pow 2) continuous_const

theorem slicePoints_locallyCompactSpace [Module.Finite ℚ B] :
    LocallyCompactSpace σ.SlicePoints := by
  let : LocallyCompactSpace (σ.Points ℝ) := σ.points_locallyCompactSpace ℝ
  let : LocallyCompactSpace σ.realSlice := σ.isClosed_realSlice.locallyCompactSpace
  exact inferInstanceAs (LocallyCompactSpace (σ.realSlice × σ.FiniteAdelicPoints))

theorem slicePoints_t2Space [Module.Finite ℚ B] : T2Space σ.SlicePoints := by
  let : T2Space (σ.Points ℝ) := σ.points_t2Space ℝ
  exact inferInstanceAs (T2Space (σ.realSlice × σ.FiniteAdelicPoints))

private theorem continuous_realScalarPoint : Continuous σ.realScalarPoint := by
  let : TopologicalSpace (ℝ ⊗[ℚ] B) := moduleTopology ℝ _
  let : IsModuleTopology ℝ (ℝ ⊗[ℚ] B) := ⟨rfl⟩
  let : ContinuousAdd (ℝ ⊗[ℚ] B) := IsModuleTopology.toContinuousAdd ℝ _
  have hc : Continuous (algebraMap ℝ (ℝ ⊗[ℚ] B)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℝ _)
  exact ((hc.units_map (algebraMap ℝ (ℝ ⊗[ℚ] B)).toMonoidHom).prodMk
    (continuous_id.pow 2)).subtype_mk _

private theorem continuous_sliceScale : Continuous σ.sliceScale := by
  have h : Continuous fun g : σ.Points ℝ => (μR g : ℝ) :=
    Units.continuous_val.comp (Points.continuous_multiplier σ ℝ)
  apply Units.continuous_iff.mpr
  exact ⟨h.abs.sqrt, h.abs.sqrt.inv₀
    (fun g => Real.sqrt_ne_zero'.2 (abs_pos.2 (μR g).ne_zero))⟩

private theorem continuous_sliceProjection [Module.Finite ℚ B] :
    Continuous σ.sliceProjection :=
  (((σ.continuous_realScalarPoint.comp σ.continuous_sliceScale).inv).mul
    continuous_id).subtype_mk _

private def normOneScale (g : σ.FiniteAdelicPoints) : ℝˣ :=
  Units.mk0 (Real.sqrt (aF g)⁻¹) (Real.sqrt_ne_zero'.2 (inv_pos.mpr (σ.finiteAbs_pos g)))

private theorem continuous_normOneScale : Continuous σ.normOneScale := by
  have h := (σ.continuous_finiteAbs.inv₀ (fun g => (σ.finiteAbs_pos g).ne')).sqrt
  apply Units.continuous_iff.mpr
  exact ⟨h, h.inv₀ (fun g => (σ.normOneScale g).ne_zero)⟩

private theorem normOneScale_sq (g : σ.FiniteAdelicPoints) :
    (σ.normOneScale g : ℝ) ^ 2 = (aF g)⁻¹ :=
  Real.sq_sqrt (inv_pos.mpr (σ.finiteAbs_pos g)).le

private theorem sliceScale_eq_normOneScale (x : σ.adelicNormOne) :
    σ.sliceScale x.val.1 = σ.normOneScale x.val.2 := by
  have hx := σ.mem_adelicNormOne.mp x.property
  have h : |(μR x.val.1 : ℝ)| = (aF x.val.2)⁻¹ := by
    rw [← one_div, eq_div_iff_mul_eq (σ.finiteAbs_pos x.val.2).ne']
    exact hx
  exact Units.ext (congrArg Real.sqrt h)

private def sliceNormOneLift (x : σ.SlicePoints) : σ.adelicNormOne :=
  ⟨(σ.realScalarPoint (σ.normOneScale x.2) * x.1.val, x.2), by
    rw [σ.mem_adelicNormOne]
    change |(μR (σ.realScalarPoint (σ.normOneScale x.2) * x.1.val) : ℝ)| * aF x.2 = 1
    rw [_root_.map_mul, multiplier_realScalarPoint, Units.val_mul, abs_mul,
      Units.val_pow_eq_pow_val, abs_of_nonneg (sq_nonneg _), σ.normOneScale_sq,
      σ.abs_multiplier_eq_one, mul_one, inv_mul_cancel₀ (σ.finiteAbs_pos x.2).ne']⟩

/-- Projection along the positive real scalars identifies the norm-one group with the slice. -/
def adelicNormOneSliceEquiv [Module.Finite ℚ B] : σ.adelicNormOne ≃ₜ* σ.SlicePoints where
  toFun x := (σ.sliceProjection x.val.1, x.val.2)
  invFun := σ.sliceNormOneLift
  left_inv x := by
    apply Subtype.ext
    change (σ.realScalarPoint (σ.normOneScale x.val.2) *
      ((σ.realScalarPoint (σ.sliceScale x.val.1))⁻¹ * x.val.1), x.val.2) = x.val
    refine Prod.ext ?_ rfl
    change σ.realScalarPoint (σ.normOneScale x.val.2) *
      ((σ.realScalarPoint (σ.sliceScale x.val.1))⁻¹ * x.val.1) = x.val.1
    rw [σ.sliceScale_eq_normOneScale x, mul_inv_cancel_left]
  right_inv x := by
    change (σ.sliceProjection (σ.sliceNormOneLift x).val.1, x.2) = (x.1, x.2)
    refine Prod.ext (Subtype.ext ?_) rfl
    change (σ.realScalarPoint (σ.sliceScale (σ.sliceNormOneLift x).val.1))⁻¹ *
      (σ.realScalarPoint (σ.normOneScale x.2) * x.1.val) = x.1.val
    rw [σ.sliceScale_eq_normOneScale (σ.sliceNormOneLift x)]
    exact inv_mul_cancel_left _ _
  map_mul' x y := by
    change (σ.sliceProjection (x.val.1 * y.val.1), x.val.2 * y.val.2) =
      (σ.sliceProjection x.val.1 * σ.sliceProjection y.val.1, x.val.2 * y.val.2)
    exact Prod.ext (_root_.map_mul σ.sliceProjection _ _) rfl
  continuous_toFun := (σ.continuous_sliceProjection.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    have h₁ : Continuous (fun x : σ.SlicePoints => x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun x : σ.SlicePoints => x.2) := continuous_snd
    exact (((σ.continuous_realScalarPoint.comp σ.continuous_normOneScale).comp h₂).mul h₁
      |>.prodMk h₂).subtype_mk _

theorem adelicNormOneSliceEquiv_diagonal [Module.Finite ℚ B] (x : σ.similitudes) :
    σ.adelicNormOneSliceEquiv ⟨_, σ.diagonal_mem_adelicNormOne x⟩ =
      σ.rationalSlicePoint x :=
  rfl

end Langlands.Shimura.AlgebraInvolution
