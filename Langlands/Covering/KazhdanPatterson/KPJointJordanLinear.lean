import Langlands.Covering.KazhdanPatterson.KPJointJordanModel

/-! # Archimedean cancellation on ordinary Jordan orbits -/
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
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open BaseChange JacquetLanglands TraceFormula Function
open private model_bi from Langlands.Covering.KazhdanPatterson.KPJointEqualModulus
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
    (P : ArchimedeanPlaceModel K 𝕜)
local notation "w" => P.place
local notation "I" => NumberField.InfinitePlace K
local notation "G" => (∀ v : I, GeneralLinear 2 (placeCompletion K (.inr v)))
local notation "L" => InfiniteCompletion K w
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "D" => jordanDilation K w
local notation "e" => modelIso P
local notation "O" => jordanAdeleOrbit K

/-- A repeated-diagonal triangle conjugated by a fixed unitary at one place. -/
def jordanUnitaryTriangle (y : G) (u : U) (d : 𝕜ˣ) (z : 𝕜) : G :=
  update y w ((e).symm ((Unitary.toUnits u)⁻¹ * triangle d d z * Unitary.toUnits u))

theorem jordanDilation_coordinates (a : Kˣ) (x : Adeles K) (hx : infiniteProjection K w x ≠ 0)
    (k : jordanCompact K) :
    ∃ (u : U) (b : (L) ≃ₜ+ 𝕜), ∀ z : L,
      (fun v : I => kpAdelicGLEval 2 (.inr v) (O a (D z * x,k)).val) =
      jordanUnitaryTriangle P (fun v => kpAdelicGLEval 2 (.inr v) (O a (D 0 * x,k)).val)
        u (jordanModelScalar P a) (b z) := by
  obtain ⟨u,b,he⟩ := model_jordanDilation P a x hx k
  refine ⟨u,b,fun z => ?_⟩
  funext v
  by_cases h : v = w
  · subst v
    rw [jordanUnitaryTriangle,update_self,← he,ContinuousMulEquiv.symm_apply_apply]
  · rw [jordanUnitaryTriangle,update_of_ne h]
    exact eval_jordanDilation_other P a x k _ (fun he => h (Sum.inr.inj he)) z

variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)

theorem splitSource_jordanUnitaryTriangle {a : G → ℂ} (ha : IsJointSphericalTest a)
    (y : G) (u : U) (d : 𝕜ˣ) (z : 𝕜) :
    kpJointSplitSource α a (jordanUnitaryTriangle P y u d z) =
    kpJointSplitSource α a (jointTriangle P y d d z) := by
  unfold kpJointSplitSource
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hb := model_bi P ((ha.splitTranslate t).2.2 w y) u⁻¹ u (triangle d d z)
  rw [map_inv] at hb
  exact hb

private local instance : MeasurableSpace (InfiniteCompletion K w) := borel _
private local instance : BorelSpace (InfiniteCompletion K w) := ⟨rfl⟩
private local instance : MeasurableSpace 𝕜 := borel _
private local instance : BorelSpace 𝕜 := ⟨rfl⟩
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
    (σ : Measure (InfiniteCompletion K P.place)) [σ.IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
local notation "A" => signedJointSource P μ s
include h

theorem signed_triangle_change (y : G) (d : 𝕜ˣ) (b : (L) ≃ₜ+ 𝕜) (c : ℂ) :
    let g := fun z => kpJointSplitSource α A (jointTriangle P y d d (b z)) * c
    Integrable g σ ∧ (∫ z, g z ∂σ) = 0 := by
  obtain ⟨hi,hz⟩ := signed_triangle_average P α (σ.map b) μ s h y (a := d) (b := d) rfl
  have hb : AEMeasurable b σ := b.continuous.measurable.aemeasurable
  exact ⟨((integrable_map_measure hi.aestronglyMeasurable hb).mp hi).mul_const c, by
    dsimp only
    rw [integral_mul_const, ← integral_map hb hi.aestronglyMeasurable,hz,zero_mul]⟩

theorem signed_linear_jordanCancellation
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ) (a : Kˣ) :
    JordanArchCancellation K w σ (ordinaryJordanAdeleTest K
      (kpJointLinearTest (kpJointSplitSource α A) f) a) := by
  intro x hx k
  obtain ⟨u,b,he⟩ := jordanDilation_coordinates P a x hx k
  let y := fun v : I => kpAdelicGLEval 2 (.inr v) (O a (D 0 * x,k)).val
  let c := ∏ᶠ v, f v (kpAdelicGLEval 2 (.inl v) (O a (D 0 * x,k)).val)
  have ht (z : L) : ordinaryJordanAdeleTest K (kpJointLinearTest (kpJointSplitSource α A) f)
      a (D z * x,k) = kpJointSplitSource α A (jointTriangle P y (jordanModelScalar P a)
        (jordanModelScalar P a) (b z)) * c := by
    rw [ordinaryJordanAdeleTest,kpJointLinearTest,he,
      splitSource_jordanUnitaryTriangle P α (signedJointSource_spherical P μ s)]
    exact congrArg (fun r => kpJointSplitSource α A _ * r) (congrArg finprod (funext fun v =>
      congrArg (f v) (eval_jordanDilation_other P a x k (.inl v) (by simp) z)))
  simp only [ht]
  exact signed_triangle_change P α σ μ s h y (jordanModelScalar P a) b c

end Langlands.KazhdanPatterson.RankTwoMoments
