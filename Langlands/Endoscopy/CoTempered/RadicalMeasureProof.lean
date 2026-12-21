import Langlands.Endoscopy.CoTempered.RadicalMeasure
import Langlands.Endoscopy.CoTempered.RadicalCoordinatesProof
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Product measure and the two chamber integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis HarmonicAnalysis.SmoothWeakIntegral

universe u g m n

namespace RadicalChart
variable {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : AdditiveHaarMeasure K) {H : Type g} [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [BorelSpace H] {d e : ℕ} (C : RadicalChart K H d e)

/-- Continuity of both charts suffices for measurability of the shear. -/
private theorem transport (f : (Fin d → K) × (Fin e → K) → H) (hf : Continuous f)
    (a : Fin d → K) (t : (Fin d → K) → (Fin e → K))
    (h : ∀ x y, f (x,y) = C.chart (a + x, t x + y)) :
    (entries μ d e).map f = C.volume μ := by
  let T := fun p : (Fin d → K) × (Fin e → K) => (a + p.1, t p.1 + p.2)
  have he : f = C.chart ∘ T := funext fun ⟨x,y⟩ => h x y
  have hc : Continuous T := by
    have hT : T = C.chart.symm ∘ f := by rw [he, ← Function.comp_assoc]; simp
    rw [hT]
    exact C.chart.symm.continuous.comp hf
  have hm : MeasurePreserving T (entries μ d e) (entries μ d e) :=
    (measurePreserving_add_left (Measure.pi fun _ : Fin d => μ.measure) a).skew_product
      (g := fun x y => t x + y) hc.snd.measurable
      (.of_forall fun x => map_add_left_eq_self (Measure.pi fun _ : Fin e => μ.measure) (t x))
  rw [he, ← Measure.map_map C.chart.continuous.measurable hm.measurable, hm.map_eq]
  rfl

variable [IsTopologicalGroup H]

private theorem invariant : (C.volume μ).IsHaarMeasure ∧ (C.volume μ).IsMulRightInvariant := by
  have : IsFiniteMeasureOnCompacts (entries μ d e) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts ((Measure.pi fun _ : Fin d => μ.measure).prod
      (Measure.pi fun _ : Fin e => μ.measure)))
  have : IsOpenPosMeasure (entries μ d e) :=
    inferInstanceAs (IsOpenPosMeasure ((Measure.pi fun _ : Fin d => μ.measure).prod
      (Measure.pi fun _ : Fin e => μ.measure)))
  have : IsFiniteMeasureOnCompacts (C.volume μ) :=
    IsFiniteMeasureOnCompacts.map (entries μ d e) C.chart
  have : IsOpenPosMeasure (C.volume μ) :=
    C.chart.continuous.isOpenPosMeasure_map C.chart.surjective
  refine ⟨{ map_mul_left_eq_self := ?_ }, ⟨?_⟩⟩
  · intro z
    obtain ⟨⟨a,b⟩, rfl⟩ := C.chart.surjective z
    unfold volume
    rw [Measure.map_map (measurable_const_mul _) C.chart.continuous.measurable]
    exact transport μ C _ (continuous_const.mul C.chart.continuous) a
      (fun x => b + C.correction a x) (C.mul a b)
  · intro z
    obtain ⟨⟨a,b⟩, rfl⟩ := C.chart.surjective z
    unfold volume
    rw [Measure.map_map (measurable_mul_const _) C.chart.continuous.measurable]
    apply transport μ C _ (C.chart.continuous.mul continuous_const) a
      (fun x => C.correction x a + b)
    intro x y
    change C.chart (x,y) * C.chart (a,b) = _
    rw [C.mul, add_comm x a, add_assoc y, add_comm y]

private theorem calibrate (ν : Measure H) [ν.IsHaarMeasure] (s : Set K)
    (h₀ : μ.measure s ≠ 0) (hfin : μ.measure s ≠ ⊤) :
    ν = C.volume μ ↔ ν (C.box s) = μ.measure s ^ (d + e) := by
  have : LocallyCompactSpace H := C.chart.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology H := C.chart.symm.secondCountableTopology
  have : (C.volume μ).IsHaarMeasure := (invariant μ C).1
  have hbox : (C.volume μ) (C.box s) = μ.measure s ^ (d + e) := by
    unfold volume box
    have hm : MeasurableEmbedding C.chart := C.chart.toMeasurableEquiv.measurableEmbedding
    rw [hm.map_apply, Set.preimage_image_eq _ C.chart.injective]
    simp [entries, pow_add]
  refine ⟨fun h => h ▸ hbox, fun h => ?_⟩
  have he := isMulLeftInvariant_eq_smul ν (C.volume μ)
  have hs : haarScalarFactor ν (C.volume μ) = 1 := by
    have hh := congrArg (fun m : Measure H => m (C.box s)) he
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hbox, h] at hh
    have h' := hh.symm.trans (one_mul (μ.measure s ^ (d+e))).symm
    rwa [ENNReal.mul_left_inj (pow_ne_zero _ h₀) (ENNReal.pow_ne_top hfin), ENNReal.coe_eq_one] at h'
  exact he.trans (by rw [hs, one_smul])

end RadicalChart

set_option maxHeartbeats 800000 in
theorem radicalMeasure : RadicalMeasureStatement.{u,g,m,n} := by
  intro K _ _ _ _ _ _ _ μ G _ _ _ _ P L N O R _ _ _ _ _ _ d e C
  have h := RadicalChart.invariant μ C
  have hi := (radicalCoordinates.{g,m,n} R (C.volume μ)).2.2.2.2
  refine ⟨h.1, h.2, RadicalChart.calibrate μ C, ?_, ?_, ?_⟩
  · intro D t ht
    exact RadicalChart.transport μ C D.chart D.chart.continuous 0 t (by simpa using ht)
  · intro π J
    rw [hi.1 π J]
    exact forall_congr' fun f => hasIntegral_map_equiv_iff C.chart.toMeasurableEquiv _
      (fun u : N => f.1.1 (R.w⁻¹ * u.val)) _
  · intro σ J
    rw [hi.2 σ J]
    exact forall_congr' fun f => hasIntegral_map_equiv_iff C.chart.toMeasurableEquiv _
      (fun u : N => f.1.1 (R.w⁻¹ * u.val)) _

end Langlands.Endoscopy.CoTempered.MainDiagram
