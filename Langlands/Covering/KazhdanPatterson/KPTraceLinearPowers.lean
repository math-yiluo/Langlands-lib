import Langlands.Covering.KazhdanPatterson.KPTracePowerOperators
import Langlands.Covering.KazhdanPatterson.KPLinearFactors

/-! # Power traces on the infinite factor of a linear summand -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary
open Langlands.Analysis Langlands.Analysis.OperatorIdeals KPArchRadial

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "ν" => leftHaarMeasure K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance (v : NumberField.InfinitePlace K) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n v.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → v.Completion))
  infer_instance
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)

theorem kpTraceLinearHaar_inv : IsInvInvariant ν := by
  let m := fun v : NumberField.InfinitePlace K => (haar : Measure (GeneralLinear (r+1) v.Completion))
  let δ := infiniteAdelicProductHaar K (r+1) m
  have : ∀ v, IsHaarMeasure (m v) := fun _ => by unfold m; infer_instance
  have : IsHaarMeasure δ := isHaarMeasure_infiniteAdelicProductHaar K (r+1) m
  have : IsInvInvariant δ := isInvInvariant_infiniteAdelicProductHaar K (r+1) m
  constructor
  change Measure.map Inv.inv ν = ν
  rw [isMulLeftInvariant_eq_smul ν δ, Measure.map_smul _ continuous_inv.measurable.aemeasurable,
    Measure.map_inv_eq_self]

variable [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)
  (g : ℕ → SmoothCompactKernel K (r+1)) (a : ℝ)

/-- A smooth family of scaled powers that acts nontrivially on the chosen linear source. -/
def KPTraceLinearPowers : Prop :=
  IsScaledPowerFamily ν (fun j => (g j).val.val) a ∧ kpLinearInfiniteOperator S (g 0) ≠ 0

namespace KPTraceLinearPowers
variable {S g a}

omit [CompactSpace (AdeleQuotient K)] in
private theorem values_of_action
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hu : IsIrreducibleUnitaryRepresentation π)
    (A : SmoothCompactKernel K (r+1) → (H →L[ℂ] H))
    (hint : ∀ f, IsIntegratedOperator ν π f (A f)) (htc : ∀ f, IsTraceClass (A f))
    (hf : IsScaledPowerFamily ν (fun j => (g j).val.val) a) (hne : A (g 0) ≠ 0) :
    ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues hf.powerBound u m ∧ u 1 ≠ 0 ∧
      ∀ k : ℕ, operatorTrace (A (g (2*k+1))) = (a : ℂ) * u k := by
  have : IsInvInvariant ν := kpTraceLinearHaar_inv
  have hn : ∀ (y : G) (x : H), ‖π y x‖ = ‖x‖ := fun y x =>
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.1.2 y) x
  have hm : ∀ x : H, AEStronglyMeasurable (fun y => π y x) ν := fun x =>
    (show Continuous (fun y => π y x) from
      hu.1.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have he (j : ℕ) : hf.integrated π hn hm j = A (g j) := by
    ext1 x
    exact (hint (g j) x).symm
  have ht : IsTraceClass (hf.integrated π hn hm 1) := by
    rw [he]
    exact htc _
  obtain ⟨u,m,hv,hnz,htr⟩ := hf.exists_powerValues π hn hm ht
  refine ⟨u,m,hv,hnz (hf.integrated_one_ne_zero π hn hm ?_),fun k => ?_⟩
  · rw [he]
    exact hne
  rw [← he (2*k+1)]
  exact (htr k).2

/-- The infinite factor in the linear distribution formula gives positive-power
traces up to a fixed nonzero scale. -/
theorem values (h : KPTraceLinearPowers S g a) :
    ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues h.1.powerBound u m ∧ u 1 ≠ 0 ∧
      ∀ k : ℕ, operatorTrace (kpLinearInfiniteOperator S (g (2*k+1))) = (a : ℂ) * u k :=
  values_of_action (kpLinearInfiniteRepresentation S) (kpLinearInfiniteRepresentation_irreducible S)
    (kpLinearInfiniteOperator S) (kpLinearInfiniteOperator_integrated S)
    (kpLinearInfiniteOperator_traceClass S) h.1 h.2

end KPTraceLinearPowers
end Langlands.KazhdanPatterson
