import Langlands.Analysis.CompactTranslationDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed translation derivatives on a compact group

A continuous right derivative differentiates through an infinitesimal left
translation by the fundamental theorem of calculus for the right orbit.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

open MeasureTheory Multiplicative Function

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous linear operator on continuous functions that translates on the right. -/
def compactRightTranslateCLM (g : K) : C(K, V) →L[ℝ] C(K, V) :=
  ContinuousMap.compCLM ℝ V ⟨fun x => x * g, continuous_id.mul continuous_const⟩

@[simp] theorem compactRightTranslateCLM_apply (g : K) (u : C(K, V)) :
    compactRightTranslateCLM g u = compactRightTranslate g u := rfl

/-- The continuous linear operator on continuous functions that translates on the left. -/
def compactLeftTranslateCLM (g : K) : C(K, V) →L[ℝ] C(K, V) :=
  ContinuousMap.compCLM ℝ V ⟨fun x => g * x, continuous_const.mul continuous_id⟩

@[simp] theorem compactLeftTranslateCLM_apply (g : K) (u : C(K, V)) :
    compactLeftTranslateCLM g u = compactLeftTranslate g u := rfl

variable [CompactSpace K]

omit [NormedSpace ℝ V] in
private theorem continuous_compactRightTranslate_orbit (γ : Multiplicative ℝ →* K)
    (hγ : Continuous γ) (u : C(K, V)) :
    Continuous (fun t : ℝ => compactRightTranslate (γ (ofAdd t)) u) :=
  continuous_compactRightTranslate.comp ((hγ.comp continuous_ofAdd).prodMk continuous_const)

/-- An orbit derivative in the supremum norm at zero gives the derivative
at every time by translation of its value. -/
theorem hasDerivAt_compactRightTranslate_of_zero (γ : Multiplicative ℝ →* K)
    {u du : C(K, V)}
    (h : HasDerivAt (fun t : ℝ => compactRightTranslate (γ (ofAdd t)) u) du 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ (ofAdd t)) u)
      (compactRightTranslate (γ (ofAdd s)) du) s := by
  have h' := h.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  have h'' := (compactRightTranslateCLM (γ (ofAdd s))).hasFDerivAt.comp_hasDerivAt s h'
  simp only [one_smul, compactRightTranslateCLM_apply, comp_def, id_eq] at h''
  apply h''.congr_of_eventuallyEq
  filter_upwards with t
  ext k
  simp only [compactRightTranslate_apply, mul_assoc, ← map_mul, ← ofAdd_add,
    ← add_sub_assoc, add_sub_cancel_left]

variable [CompleteSpace V]

private def compactRightTranslateIntegral (γ : Multiplicative ℝ →* K) (hγ : Continuous γ)
    (s : ℝ) : C(K, V) →L[ℝ] C(K, V) := by
  let f (u : C(K, V)) (t : ℝ) := compactRightTranslate (γ (ofAdd t)) u
  have hf (u : C(K, V)) : Continuous (f u) := continuous_compactRightTranslate_orbit γ hγ u
  let A : C(K, V) →ₗ[ℝ] C(K, V) :=
    { toFun := fun u => ∫ t in 0..s, f u t
      map_add' := fun u v => by
        simpa only [f, ← compactRightTranslateCLM_apply, map_add] using
          intervalIntegral.integral_add ((hf u).intervalIntegrable 0 s)
            ((hf v).intervalIntegrable 0 s)
      map_smul' := fun c u => by
        simpa only [f, ← compactRightTranslateCLM_apply, map_smul, RingHom.id_apply] using
          intervalIntegral.integral_smul c (f u) }
  refine A.mkContinuous |s| fun u => ?_
  change ‖∫ t in 0..s, f u t‖ ≤ |s| * ‖u‖
  have hb (t : ℝ) : ‖f u t‖ ≤ ‖u‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun k => u.norm_coe_le_norm _
  simpa only [sub_zero, mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := f u) fun t _ => hb t)

/-- If the left derivative exists for both a function and its right derivative,
then the right derivative of the left derivative exists and equals the left
derivative of the right derivative. All derivatives use the supremum norm. -/
theorem hasDerivAt_compactRightTranslate_of_left (γ : Multiplicative ℝ →* K) (hγ : Continuous γ)
    (α : Multiplicative ℝ →* K) {u du lu ldu : C(K, V)}
    (hu : HasDerivAt (fun t : ℝ => compactRightTranslate (γ (ofAdd t)) u) du 0)
    (hlu : HasDerivAt (fun t : ℝ => compactLeftTranslate (α (ofAdd t)) u) lu 0)
    (hldu : HasDerivAt (fun t : ℝ => compactLeftTranslate (α (ofAdd t)) du) ldu 0) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ (ofAdd t)) lu) ldu 0 := by
  let A := compactRightTranslateIntegral (V := V) γ hγ
  have hA (s : ℝ) : A s du = compactRightTranslate (γ (ofAdd s)) u - u := by
    change (∫ t in 0..s, compactRightTranslate (γ (ofAdd t)) du) = _
    simpa only [ofAdd_zero, map_one, compactRightTranslate_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_compactRightTranslate_of_zero γ hu t)
        ((continuous_compactRightTranslate_orbit γ hγ du).intervalIntegrable 0 s)
  have he (s : ℝ) : compactRightTranslate (γ (ofAdd s)) lu - lu = A s ldu := by
    let B := compactRightTranslateCLM (V := V) (γ (ofAdd s)) - ContinuousLinearMap.id ℝ C(K, V)
    have hB := B.hasFDerivAt.comp_hasDerivAt 0 hlu
    have hD := (A s).hasFDerivAt.comp_hasDerivAt 0 hldu
    have hBA (t : ℝ) : B (compactLeftTranslate (α (ofAdd t)) u) =
        A s (compactLeftTranslate (α (ofAdd t)) du) := by
      let L := compactLeftTranslateCLM (V := V) (α (ofAdd t))
      have hLR (v : C(K, V)) (r : ℝ) :
          L (compactRightTranslate (γ (ofAdd r)) v) =
            compactRightTranslate (γ (ofAdd r)) (L v) := by
        ext k
        simp [L, mul_assoc]
      calc
        B (compactLeftTranslate (α (ofAdd t)) u) = L (B u) := by
          change B (L u) = L (B u)
          simp only [B, sub_apply, ContinuousLinearMap.id_apply,
            compactRightTranslateCLM_apply, map_sub, hLR]
        _ = L (A s du) := by
          rw [hA]
          rfl
        _ = A s (compactLeftTranslate (α (ofAdd t)) du) := by
          change L (∫ r in 0..s, compactRightTranslate (γ (ofAdd r)) du) =
            ∫ r in 0..s, compactRightTranslate (γ (ofAdd r)) (L du)
          rw [← L.intervalIntegral_comp_comm
            ((continuous_compactRightTranslate_orbit γ hγ du).intervalIntegrable 0 s)]
          simp only [hLR]
    exact hB.unique (hD.congr_of_eventuallyEq (Filter.Eventually.of_forall hBA))
  have hc := continuous_compactRightTranslate_orbit γ hγ ldu
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simp only [ofAdd_zero, map_one, compactRightTranslate_one] at hd
  have hh := hd.add_const lu
  apply hh.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => (sub_eq_iff_eq_add.mp (he s))

end Langlands.Analysis
