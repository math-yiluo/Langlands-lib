import Langlands.Covering.KazhdanPatterson.KPLinearHeightMass
import Langlands.Global.AdelicGLBorelBandCover
import Langlands.Global.PositiveRealTorusLog

noncomputable section

set_option autoImplicit false
open MeasureTheory NumberField
open scoped NNReal

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Global.ArchimedeanGL
open PrimitiveAdelicHeight PositiveRealTorus

variable (K : Type*) [Field K] [NumberField K]

private def diagEntries (t : ℝ) (i : Fin 2) : Ideles K :=
  IdeleAbsoluteValue.normSection K (PositiveRealTorus.expUnit (if i = 0 then t else 0))

private def diagShift (t : ℝ) : InfiniteAdelicGL K 2 :=
  AdelicGL.infinite K 2 (borelDiagonal K 2 (diagEntries K t)).val

private theorem continuous_diagShift : Continuous (diagShift K) := by
  have hd : Continuous (diagEntries K) := by
    apply continuous_pi
    intro i
    apply (IdeleAbsoluteValue.normSection K).continuous.comp
    apply PositiveRealTorus.continuous_expUnit.comp
    by_cases h : i = 0 <;> simp [h, continuous_const, continuous_id']
  exact (AdelicGL.infinite K 2).continuous.comp
    (continuous_subtype_val.comp ((continuous_borelDiagonal K 2).comp hd))

private theorem ofInfinite_diagShift (t : ℝ) : AdelicGL.ofInfinite K 2 (diagShift K t) =
    (borelDiagonal K 2 (diagEntries K t)).val := by
  apply AdelicGL.ext_infinite_finite K 2
  · rw [AdelicGL.infinite_ofInfinite]
    rfl
  rw [AdelicGL.finite_ofInfinite]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles K)) i j =
    (Matrix.diagonal (fun l => (diagEntries K t l).val) i j).2
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
    rfl

private def coord (i : Fin 2) (g : InfiniteAdelicGL K 2) : ℝ :=
  Real.log (((iwasawaNorm K 2 i (AdelicGL.ofInfinite K 2 g)).val : ℝ≥0) : ℝ)

private theorem continuous_coord (i : Fin 2) : Continuous (coord K i) := by
  apply Continuous.log
  · exact NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((continuous_iwasawaNorm K 2 i).comp (AdelicGL.ofInfinite K 2).continuous))
  exact fun _ => NNReal.coe_ne_zero.mpr (Units.ne_zero _)

private theorem coord_shift (i : Fin 2) (t : ℝ) (g : InfiniteAdelicGL K 2) :
    coord K i (diagShift K t * g) = (if i = 0 then t else 0) + coord K i g := by
  have he : upperTriangularNorm K 2 i (borelDiagonal K 2 (diagEntries K t)) =
      PositiveRealTorus.expUnit (if i = 0 then t else 0) := by
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K 2 _ i) = _
    rw [upperTriangularDiagonal_borelDiagonal, diagEntries, IdeleAbsoluteValue.full_normSection]
  unfold coord
  rw [map_mul, ofInfinite_diagShift, iwasawaNorm_mul_left, he, Units.val_mul, NNReal.coe_mul,
    Real.log_mul (NNReal.coe_ne_zero.mpr (Units.ne_zero _)) (NNReal.coe_ne_zero.mpr (Units.ne_zero _)),
    log_expUnit]

private theorem coord_compact (i : Fin 2) (k : standardInfiniteCompact K 2) : coord K i k.val = 0 := by
  have hk : AdelicGL.ofInfinite K 2 k.val ∈ standardCompact K 2 := by
    rw [mem_standardCompact_iff, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite]
    exact ⟨k.property, Subgroup.one_mem _⟩
  have he : iwasawaNorm K 2 i (AdelicGL.ofInfinite K 2 k.val) = 1 := by
    simpa using iwasawaNorm_borel_mul_compact K 2 i 1 ⟨_, hk⟩
  rw [coord, he]
  simp

/-- The logarithm of the ratio of the two archimedean Iwasawa norms. -/
def kpRankTwoArchHeight (g : InfiniteAdelicGL K 2) : ℝ := coord K 0 g - coord K 1 g

theorem continuous_kpRankTwoArchHeight : Continuous (kpRankTwoArchHeight K) :=
  (continuous_coord K 0).sub (continuous_coord K 1)

theorem kpRankTwoArchHeight_compact (k : standardInfiniteCompact K 2) :
    kpRankTwoArchHeight K k.val = 0 := by simp [kpRankTwoArchHeight, coord_compact]

theorem exists_kpRankTwoArchHeight_shift : ∃ a : ℝ → InfiniteAdelicGL K 2,
    Continuous a ∧ ∀ t g, kpRankTwoArchHeight K (a t * g) = t + kpRankTwoArchHeight K g := by
  refine ⟨diagShift K, continuous_diagShift K, fun t g => ?_⟩
  simp [kpRankTwoArchHeight, coord_shift, add_sub_assoc]

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (standardInfiniteCompact K 2)] [BorelSpace (standardInfiniteCompact K 2)]
  (ρ : Measure (standardInfiniteCompact K 2)) [IsProbabilityMeasure ρ]

/-- The scalar mass associated to the normalized rank-two Borel section at infinity. -/
def kpRankTwoBorelMass (φ : SmoothCompactKernel K 2) : ℂ :=
  kpArchSpectralMass μ (kpHeightSection (fun k : standardInfiniteCompact K 2 => k.val)
    (kpRankTwoArchHeight K)) (ρ.prod volume) φ

theorem kpRankTwoBorelMass_unbounded (R : ℝ) (hR : 0 < R) :
    ∃ φ : SmoothCompactKernel K 2, R * (∫ g, ‖φ.val.val g‖ ∂μ) ^ 2 < ‖kpRankTwoBorelMass K μ ρ φ‖ := by
  obtain ⟨a, ha, hs⟩ := exists_kpRankTwoArchHeight_shift K
  have : FirstCountableTopology (InfiniteAdelicGL K 2) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  have : FirstCountableTopology (standardInfiniteCompact K 2) :=
    TopologicalSpace.Subtype.firstCountableTopology (standardInfiniteCompact K 2 : Set (InfiniteAdelicGL K 2))
  exact kpHeightSection_unbounded μ _ _ a ρ continuous_subtype_val
    (continuous_kpRankTwoArchHeight K) ha hs (kpRankTwoArchHeight_compact K) R hR

end Langlands.KazhdanPatterson
