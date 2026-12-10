import Langlands.Analysis.CompactWeightedIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Averages of left translates of compactly supported tests -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

open Function MeasureTheory Set
open scoped CompactlySupported Pointwise

variable {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (η : Measure X) [IsFiniteMeasureOnCompacts η]
  (j : C(X, G)) (w : C_c(X, ℂ)) (b : C_c(G, ℂ))

omit [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup G] [T2Space G]
  [IsFiniteMeasureOnCompacts η] in
private theorem mem_translateAverageSupport {x : X} {g : G}
    (h : w x * b ((j x)⁻¹ * g) ≠ 0) : g ∈ (j '' tsupport w) * tsupport b :=
  ⟨j x, ⟨x, subset_tsupport w (left_ne_zero_of_mul h), rfl⟩,
    (j x)⁻¹ * g, subset_tsupport b (right_ne_zero_of_mul h), mul_inv_cancel_left _ _⟩

omit [BorelSpace X] [IsTopologicalGroup G] [T2Space G] [IsFiniteMeasureOnCompacts η] in
private theorem support_translateAverage_subset :
    support (fun g => ∫ x, w x * b ((j x)⁻¹ * g) ∂η) ⊆ (j '' tsupport w) * tsupport b := by
  intro g hg
  by_contra ht
  apply hg
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x =>
    not_not.mp fun h => ht (mem_translateAverageSupport j w b h))

/-- Integrate a compactly supported family of left translates of a compactly
supported test. The family of translating elements is given by `j`. -/
def compactlySupportedLeftTranslateAverage : C_c(G, ℂ) where
  toFun g := ∫ x, w x * b ((j x)⁻¹ * g) ∂η
  continuous_toFun := by
    let S := tsupport w
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp w.hasCompactSupport
    let ηS : Measure S := η.comap Subtype.val
    let hS : MeasurableSet S := isClosed_closure.measurableSet
    let _ : IsFiniteMeasure ηS := ⟨by
      change η.comap (Subtype.val : S → X) univ < ⊤
      rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, image_univ, Subtype.range_coe]
      exact w.hasCompactSupport.measure_lt_top⟩
    let wS : C(S, ℂ) := ⟨fun x => w x, w.continuous.comp continuous_subtype_val⟩
    let A : C(G × S, ℂ) :=
      ⟨fun gx => b ((j gx.2)⁻¹ * gx.1),
        b.continuous.comp (((j.continuous.comp continuous_subtype_val).comp continuous_snd).inv.mul
          continuous_fst)⟩
    have he (g : G) :
        (∫ x, w x * b ((j x)⁻¹ * g) ∂η) =
          compactWeightedIntegral ηS wS (ContinuousMap.curry A g) := by
      change (∫ x, w x * b ((j x)⁻¹ * g) ∂η) =
        ∫ x : S, b ((j x)⁻¹ * g) • w x ∂ηS
      rw [integral_subtype_comap hS (fun x => b ((j x)⁻¹ * g) • w x)]
      simp only [smul_eq_mul, mul_comm (b _)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])).symm
    simp_rw [he]
    exact (compactWeightedIntegral ηS wS).continuous.comp (ContinuousMap.curry A).continuous
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact
      ((w.hasCompactSupport.image j.continuous).mul b.hasCompactSupport)
      (support_translateAverage_subset η j w b)

omit [T2Space G] in
@[simp]
theorem compactlySupportedLeftTranslateAverage_apply (g : G) :
    compactlySupportedLeftTranslateAverage η j w b g = ∫ x, w x * b ((j x)⁻¹ * g) ∂η :=
  rfl

/-- The averaged test is supported in the product of the image of the
parameter support and the original test support. -/
theorem tsupport_compactlySupportedLeftTranslateAverage_subset :
    tsupport (compactlySupportedLeftTranslateAverage η j w b) ⊆
      (j '' tsupport w) * tsupport b :=
  closure_minimal (support_translateAverage_subset η j w b)
    ((w.hasCompactSupport.image j.continuous).mul b.hasCompactSupport).isClosed

section IntegratedAction

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (π : G →* (V →L[ℂ] V)) (hπ : ∀ v, Continuous (fun g => π g v))

include hπ in
/-- For a left-invariant measure, integrating the averaged test against a
representation is the weighted orbit average of the original integrated vector. -/
theorem integral_compactlySupportedLeftTranslateAverage_smul (v : V) :
    (∫ g, compactlySupportedLeftTranslateAverage η j w b g • π g v ∂μ) =
      ∫ x, w x • π (j x) (∫ g, b g • π g v ∂μ) ∂η := by
  let F (x : X) (g : G) : V := (w x * b ((j x)⁻¹ * g)) • π g v
  have hF : Continuous (uncurry F) :=
    ((w.continuous.comp continuous_fst).mul
      (b.continuous.comp ((j.continuous.comp continuous_fst).inv.mul continuous_snd))).smul
      ((hπ v).comp continuous_snd)
  have hFc : HasCompactSupport (uncurry F) := by
    have hK := (w.hasCompactSupport.image j.continuous).mul b.hasCompactSupport
    apply (w.hasCompactSupport.prod hK).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closure.prod hK.isClosed)
    rintro ⟨x, g⟩ hg
    have hn : w x * b ((j x)⁻¹ * g) ≠ 0 := fun h =>
      hg (show F x g = 0 by simp [F, h])
    exact ⟨subset_tsupport w (left_ne_zero_of_mul hn), mem_translateAverageSupport j w b hn⟩
  have hb : Integrable (fun g => b g • π g v) μ :=
    (b.continuous.smul (hπ v)).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right
  have htranslate (x : X) :
      (∫ g, F x g ∂μ) = w x • π (j x) (∫ g, b g • π g v ∂μ) := by
    rw [← integral_mul_left_eq_self (F x) (j x)]
    have he (g : G) : F x (j x * g) = w x • π (j x) (b g • π g v) := by
      simp only [F, inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul, smul_smul]
    simp_rw [he, integral_smul, (π (j x)).integral_comp_comm hb]
  calc
    _ = ∫ g, (∫ x, F x g ∂η) ∂μ := by
      simp only [compactlySupportedLeftTranslateAverage_apply, ← integral_smul_const, F]
    _ = ∫ x, (∫ g, F x g ∂μ) ∂η := (integral_integral_swap_of_hasCompactSupport hF hFc).symm
    _ = _ := by simp only [htranslate]

end IntegratedAction

end Langlands.Analysis
