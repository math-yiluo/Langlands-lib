import Langlands.Covering.KazhdanPatterson.KPJointJordanTriangle
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanAdeleOrbit

/-! # Local coordinates of the adèlic Jordan line -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open scoped Classical Matrix.Norms.Operator NNReal
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.Global.AdelicGroupPoints
  Langlands.Global.PrimitiveAdelicHeight Langlands.Global.AdelicBlockDeterminantCharacter
open KPArchRadial KTheory
open GeneralLinear (scalar)
open private modelIso_get from Langlands.Covering.KazhdanPatterson.KPArchJointCancellation
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
    (P : ArchimedeanPlaceModel K 𝕜)
local notation "w" => P.place
local notation "L" => InfiniteCompletion K w
local notation "N" => AdelicGL.determinantNormOne K 2
local notation "A" => Adeles K
local notation "H" => jordanCompact K
local notation "M" => GeneralLinear 2 𝕜
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "D" => jordanDilation K w
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "v₀" => (Sum.inr w : KTheory.NumberFieldPlace K)
local notation "B" => kpAdelicGLEval 2 v₀
local notation "e" => modelIso P
local notation "p" => infiniteProjection K w
local notation "O" => jordanAdeleOrbit K

/-- The rational scalar in the real or complex model of the selected place. -/
def jordanModelScalar (a : Kˣ) : 𝕜ˣ :=
  Units.map P.ringEquiv.toMonoidHom (infiniteIdeleProjection K w (diagonalUnits K a))

private theorem eval_shear (v : KTheory.NumberFieldPlace K) (x : A) :
    kpAdelicGLEval 2 v (jordanAdeleShear K x).val = splitShear (kpAdeleEval v x) := by
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val]
  fin_cases i <;> fin_cases j <;> simp [jordanAdeleShear, splitShear]

theorem eval_jordanDilation_other (a : Kˣ) (x : A) (k : H) (v : KTheory.NumberFieldPlace K)
    (hv : v ≠ v₀) (z : L) :
    kpAdelicGLEval 2 v (O a (D z * x,k)).val = kpAdelicGLEval 2 v (O a (D 0 * x,k)).val := by
  have hd : kpAdeleEval v (D z) = kpAdeleEval v (D 0) := by
    cases v with
    | inl u => rfl
    | inr u =>
      have hn : u ≠ w := fun h => hv (congrArg Sum.inr h)
      change Pi.mulSingle w z u = Pi.mulSingle w (0 : L) u
      rw [Pi.mulSingle_eq_of_ne hn, Pi.mulSingle_eq_of_ne hn]
  simp only [jordanAdeleOrbit, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, eval_shear, hd]

theorem model_jordanCompact (k : H) : ∃ u : U, e (B k.val.val) = Unitary.toUnits u := by
  let g := AdelicGL.infinite K 2 k.val.val
  have hk := (mem_standardInfiniteCompact_iff K 2 g).mp
    ((mem_standardCompact_iff K 2 k.val.val).mp k.property).1
  have hm : (getMatrix P g).val ∈ U := by
    cases P with
    | ofIsReal hv => exact hk.1 ⟨_,hv⟩
    | ofIsComplex hv => exact hk.2 ⟨_,hv⟩
  refine ⟨⟨_,hm⟩,?_⟩
  have he : B k.val.val = jointCoordinates K g w := Units.ext (Matrix.ext fun _ _ => rfl)
  rw [he,modelIso_get]
  exact Units.ext rfl

private theorem model_jordanAdeleShear (x : A) :
    e (B (jordanAdeleShear K x).val) = splitShear (P.ringEquiv (p x)) := by
  rw [eval_shear,modelIso_apply]
  apply Units.ext
  ext i j
  change P.ringEquiv ((splitShear (p x)).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [splitShear]

private theorem model_rational_scalar (a : Kˣ) :
    e (B (R (scalar a)).val) = scalar (jordanModelScalar P a) := by
  rw [modelIso_apply]
  change Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom
    (Matrix.GeneralLinearGroup.map (kpAdeleEval v₀)
      (Matrix.GeneralLinearGroup.map (algebraMap K A) (scalar a))) = _
  simp only [GeneralLinear.scalar, Matrix.GeneralLinearGroup.map_scalar]
  exact Matrix.GeneralLinearGroup.map_scalar P.ringEquiv.toRingHom _

private theorem triangle_from_shear (a : 𝕜ˣ) (x : 𝕜) :
    scalar a * splitShear x = triangle a a ((‖(a : 𝕜)‖ : 𝕜)⁻¹ * (a : 𝕜) * x) := by
  have ha : (‖(a : 𝕜)‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr a.ne_zero).ne'
  apply Units.ext
  rw [Units.val_mul, triangle_val, ← sq, Real.sqrt_sq (norm_nonneg _)]
  change Matrix.scalar (Fin 2) (a : 𝕜) * _ = _
  rw [Matrix.scalar_apply]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [splitShear, ← mul_assoc, ha]

theorem model_jordanDilation (a : Kˣ) (x : A) (hx : p x ≠ 0) (k : H) :
    ∃ (u : U) (b : (L) ≃ₜ+ 𝕜), ∀ z : L,
      e (B (O a (D z * x,k)).val) = (Unitary.toUnits u)⁻¹ *
        triangle (jordanModelScalar P a) (jordanModelScalar P a) (b z) * Unitary.toUnits u := by
  let d := jordanModelScalar P a
  let c := (‖(d : 𝕜)‖ : 𝕜)⁻¹ * (d : 𝕜) * P.ringEquiv (p x)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr
    (norm_pos_iff.mpr d.ne_zero).ne')) d.ne_zero) ((map_ne_zero P.ringEquiv).mpr hx)
  let b : (L) ≃ₜ+ 𝕜 := { P.ringEquiv.toAddEquiv with
    continuous_toFun := P.isometry_ringEquiv.continuous
    continuous_invFun := P.isometry_ringEquiv_symm.continuous }
  obtain ⟨u,hu⟩ := model_jordanCompact P k
  refine ⟨u,b.trans (ContinuousAddEquiv.mulLeft (Units.mk0 c hc)),fun z => ?_⟩
  simp only [jordanAdeleOrbit, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hu,
    model_jordanAdeleShear, model_rational_scalar, triangle_from_shear]
  have he : (‖(d : 𝕜)‖ : 𝕜)⁻¹ * (d : 𝕜) * (P.ringEquiv (p (D z)) * P.ringEquiv (p x)) =
      c * P.ringEquiv z := by
    change _ * (P.ringEquiv (Pi.mulSingle w z w) * P.ringEquiv (p x)) = _
    rw [Pi.mulSingle_eq_same]
    unfold c
    ring
  rw [he]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
