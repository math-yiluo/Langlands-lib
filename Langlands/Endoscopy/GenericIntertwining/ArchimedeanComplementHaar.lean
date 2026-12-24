import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementTopology
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Haar comparison for invariant measures on Weyl integration domains -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure
open scoped NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open QuotientIntegration

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q) (hw : w.HasOppositeRepresentatives)

/-- Invert the unique complementary representative to interchange right and left actions. -/
def invertedSection : w.domain ≃ₜ w.complement :=
  (w.complementHomeomorph hw).symm.trans (Homeomorph.inv _)

theorem invertedSection_apply (x : w.domain) :
    w.invertedSection hw x = ((w.complementHomeomorph hw).symm x)⁻¹ := rfl

theorem invertedSection_translate (u : w.complement) (x : w.domain) :
    w.invertedSection hw (rightTranslate w.intersection u.val⁻¹ x) = u * w.invertedSection hw x := by
  obtain ⟨v, rfl⟩ := (w.complementHomeomorph hw).surjective x
  change w.invertedSection hw (w.complementHomeomorph hw (v * u⁻¹)) = _
  simp only [invertedSection_apply, Homeomorph.symm_apply_apply, mul_inv_rev, inv_inv]

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ ν : Measure w.domain}

section Complement

variable [MeasurableSpace w.complement] [BorelSpace w.complement]

theorem leftInvariant_invertedSection
    (h : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ) :
    IsMulLeftInvariant (μ.map (w.invertedSection hw)) := by
  constructor
  intro u
  have he : (fun v => u * v) ∘ w.invertedSection hw =
      w.invertedSection hw ∘ rightTranslate w.intersection u.val⁻¹ :=
    funext fun x => (w.invertedSection_translate hw u x).symm
  have hu : Measurable (fun v : w.complement => u * v) :=
    (continuous_const.mul continuous_id).measurable
  rw [Measure.map_map hu (w.invertedSection hw).measurable,
    he, ← Measure.map_map (w.invertedSection hw).measurable (h _).measurable, (h _).map_eq]

theorem haar_invertedSection [IsFiniteMeasureOnCompacts μ]
    (h : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ) (hμ : μ ≠ 0) :
    IsHaarMeasure (μ.map (w.invertedSection hw)) := by
  have := R.t2Space
  have := w.locallyCompact_complement
  have := w.secondCountable_complement
  have := w.leftInvariant_invertedSection hw h
  have := IsFiniteMeasureOnCompacts.map μ (w.invertedSection hw)
  have : NeZero (μ.map (w.invertedSection hw)) :=
    ⟨(Measure.map_ne_zero_iff (w.invertedSection hw).measurable.aemeasurable).mpr hμ⟩
  exact { toIsOpenPosMeasure := inferInstance }

end Complement

include hw in
theorem measure_eq_smul [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ) (hμ : μ ≠ 0)
    (k : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) ν ν) (hν : ν ≠ 0) :
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • ν := by
  let : MeasurableSpace w.complement := borel _
  have : BorelSpace w.complement := ⟨rfl⟩
  have := R.t2Space
  have := w.locallyCompact_complement
  have := w.secondCountable_complement
  have := w.haar_invertedSection hw h hμ
  have := w.haar_invertedSection hw k hν
  let e := w.invertedSection hw
  refine ⟨_, haarScalarFactor_pos_of_isHaarMeasure (μ.map e) (ν.map e), ?_⟩
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_smul _ e.measurable.aemeasurable]
  exact isMulLeftInvariant_eq_smul (μ.map e) (ν.map e)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
