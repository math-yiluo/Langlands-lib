import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRadicalModulus
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementHaar
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Weyl quotient measures from Haar measure on the opposite complement -/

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
  {P Q : ParabolicPair R} (w : WeylLift P Q)
  [MeasurableSpace w.domain] [BorelSpace w.domain]

theorem exists_invariant_measure :
    ∃ ν : Measure w.domain, ν ≠ 0 ∧ ν.Regular ∧
      ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) ν ν := by
  have := R.t2Space
  have := R.secondCountableTopology
  have := locallyCompact_radical Q
  have : LocallyCompactSpace w.intersection := w.isClosed_intersection.locallyCompactSpace
  have : SecondCountableTopology (radical Q) :=
    inferInstanceAs (SecondCountableTopology ↥(radical Q : Set G))
  have : SecondCountableTopology w.intersection :=
    inferInstanceAs (SecondCountableTopology ↥(w.intersection : Set (radical Q)))
  let : MeasurableSpace (radical Q) := borel _
  have : BorelSpace (radical Q) := ⟨rfl⟩
  let : MeasurableSpace w.intersection := borel _
  have : BorelSpace w.intersection := ⟨rfl⟩
  let μ := (Measure.haar : Measure (radical Q))
  let κ := (Measure.haar : Measure w.intersection)
  have := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one modular_radical μ
  have := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one w.modular_intersection κ
  obtain ⟨ν, hν⟩ := compatibleMeasureExists w.intersection w.isClosed_intersection μ κ
  exact ⟨ν, hν.nonzero, hν.regular, hν.right_invariant⟩

variable (hw : w.HasOppositeRepresentatives)
  [MeasurableSpace w.complement] [BorelSpace w.complement]
  (μ : Measure w.complement) [IsHaarMeasure μ]

/-- The direct pushforward of Haar measure by the quotient projection on the complement. -/
def quotientHaar : Measure w.domain := μ.map (w.complementHomeomorph hw)

theorem quotientHaar_ne_zero : w.quotientHaar hw μ ≠ 0 :=
  (Measure.map_ne_zero_iff (w.complementHomeomorph hw).measurable.aemeasurable).mpr (NeZero.ne μ)

theorem finite_quotientHaar : IsFiniteMeasureOnCompacts (w.quotientHaar hw μ) :=
  IsFiniteMeasureOnCompacts.map μ (w.complementHomeomorph hw)

theorem sigmaFinite_quotientHaar : SigmaFinite (w.quotientHaar hw μ) := by
  have := w.secondCountable_complement
  have := w.locallyCompact_complement
  exact (w.complementHomeomorph hw).toMeasurableEquiv.sigmaFinite_map

omit [IsHaarMeasure μ] in
theorem map_quotientHaar : (w.quotientHaar hw μ).map (w.invertedSection hw) = μ.inv := by
  rw [quotientHaar, Measure.map_map (w.invertedSection hw).measurable
    (w.complementHomeomorph hw).measurable]
  have eq : w.invertedSection hw ∘ w.complementHomeomorph hw = Inv.inv := by
    funext x
    simp only [Function.comp_apply, invertedSection_apply, Homeomorph.symm_apply_apply]
  rw [eq]
  rfl

theorem quotientHaar_right (n : radical Q) :
    MeasurePreserving (rightTranslate w.intersection n) (w.quotientHaar hw μ)
      (w.quotientHaar hw μ) := by
  obtain ⟨ν, hν, hreg, hr⟩ := w.exists_invariant_measure
  have := R.t2Space
  have := w.locallyCompact_complement
  have := w.secondCountable_complement
  have := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one w.modular_complement μ
  have := w.haar_invertedSection hw hr hν
  let e := w.invertedSection hw
  have he : w.quotientHaar hw μ = haarScalarFactor μ.inv (ν.map e) • ν := by
    apply e.measurableEmbedding.map_injective
    rw [Measure.map_smul _ e.measurable.aemeasurable, w.map_quotientHaar]
    exact isMulLeftInvariant_eq_smul μ.inv (ν.map e)
  rw [he]
  refine ⟨(hr n).measurable, ?_⟩
  rw [Measure.map_smul _ (hr n).measurable.aemeasurable, (hr n).map_eq]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
