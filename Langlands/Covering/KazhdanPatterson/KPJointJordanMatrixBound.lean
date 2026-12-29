import Langlands.Covering.KazhdanPatterson.KPJointJordanModel
import Langlands.Global.ArchimedeanGL

/-! # Archimedean matrix variation on an adèlic Jordan orbit -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Global Global.AdelicGroupPoints Global.GeneralLinearGroupPoints JacquetLanglands
open Global.AdelicBlockDeterminantCharacter Global.ArchimedeanGL
open GeneralLinear (scalar)
open NumberField NumberField.InfinitePlace.Completion
open scoped Classical Matrix.Norms.Operator NNReal
variable (K : Type) [Field K] [NumberField K]
local notation "H" => jordanCompact K
local notation "A" => Adeles K
local notation "U" => jordanAdeleShear K
local notation "O" => jordanAdeleOrbit K
local notation "τ" => InfiniteAdeleRing.ringEquiv_mixedSpace K
local notation "M" => ArchimedeanMatrix K 2
private local instance : CompactSpace (↥H) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)

/-- The underlying archimedean matrix in the mixed Banach algebra. -/
def jordanArchMatrix : AdelicGL K 2 →* ArchimedeanMatrix K 2 :=
  (Units.coeHom M).comp ((archimedeanGLCoordinates K 2).toMonoidHom.comp
    (AdelicGL.infinite K 2).toMonoidHom)
local notation "Q" => jordanArchMatrix K

theorem continuous_jordanArchMatrix : Continuous (Q) :=
  Units.continuous_val.comp ((archimedeanGLCoordinates K 2).continuous.comp (AdelicGL.infinite K 2).continuous)

private theorem mixed_bound {b : A} {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ w : NumberField.InfinitePlace K, ‖b.1 w‖ ≤ R) : ‖τ b.1‖ ≤ R := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hr).mpr ?_) ((pi_norm_le_iff_of_nonneg hr).mpr ?_)
  · intro v
    change ‖extensionEmbeddingOfIsReal v.property (b.1 v.val)‖ ≤ R
    rw [(isometry_extensionEmbeddingOfIsReal v.property).norm_map_of_map_zero (map_zero _)]
    exact hb _
  · intro v
    change ‖extensionEmbedding v.val (b.1 v.val)‖ ≤ R
    rw [(isometry_extensionEmbedding v.val).norm_map_of_map_zero (map_zero _)]
    exact hb _

private theorem shear_bound {b : A} {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ w : NumberField.InfinitePlace K, ‖b.1 w‖ ≤ R) (y : A) :
    ‖Q (U (y-b)).val - Q (U y).val‖ ≤ R := by
  have he : Q (U (y-b)).val - Q (U y).val = (!![0,-τ b.1;0,0] : M) := by
    apply Matrix.ext
    intro i j
    change τ ((splitShear (y-b) i j).1) - τ ((splitShear y i j).1) = _
    fin_cases i <;> fin_cases j
    · exact sub_self _
    · change τ (y.1 - b.1) - τ y.1 = -τ b.1
      rw [map_sub, sub_right_comm, sub_self, zero_sub]
    · exact sub_self _
    · exact sub_self _
  rw [he]
  let r : ℝ≥0 := ⟨R,hr⟩
  have hn : ‖τ b.1‖₊ ≤ r := NNReal.coe_le_coe.mp (mixed_bound K hr hb)
  change (‖(!![0,-τ b.1;0,0] : M)‖₊ : ℝ) ≤ (r : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [Matrix.linfty_opNNNorm_def]
  apply Finset.sup_le
  intro i _
  fin_cases i
  · simpa [Fin.sum_univ_two] using hn
  · simp [Fin.sum_univ_two]

/-- The bound is independent of the original shear and the compact conjugator. -/
theorem jordanArchMatrix_bound (a : Kˣ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : A) (R : ℝ), 0 ≤ R →
      (∀ w : NumberField.InfinitePlace K, ‖b.1 w‖ ≤ R) → ∀ y k,
        ‖Q (O a (y-b,k)).val - Q (O a (y,k)).val‖ ≤ L * R := by
  let X (k : H) := Q k.val.val⁻¹ * Q (kpTraceNormOneEmbedding K 2 (scalar a)).val
  let Y (k : H) := Q k.val.val
  have hk : Continuous (fun k : H => k.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have hx : Continuous X := ((continuous_jordanArchMatrix K).comp hk.inv).mul continuous_const
  have hy : Continuous Y := (continuous_jordanArchMatrix K).comp hk
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn (hx.norm.mul hy.norm).continuousOn
  have he (y : A) (k : H) : Q (O a (y,k)).val = X k * Q (U y).val * Y k := by
    simp only [jordanAdeleOrbit,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,X,Y,mul_assoc]
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro b R hr hb y k
  rw [he,he,← sub_mul,← mul_sub]
  have hl : ‖X k‖ * ‖Y k‖ ≤ |L| :=
    (le_abs_self _).trans ((hL k (Set.mem_univ _)).trans (le_abs_self _))
  calc
    _ ≤ (‖X k‖ * ‖Q (U (y-b)).val - Q (U y).val‖) * ‖Y k‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |L| * R := by
      rw [mul_right_comm]
      exact mul_le_mul hl (shear_bound K hr hb y) (norm_nonneg _) (abs_nonneg _)

end Langlands.KazhdanPatterson.RankTwoMoments
