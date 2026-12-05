import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank
import Langlands.Representation.NormalizedIntertwining.UnnormalizedZeroRank

/-!
# Existence of rational presentations of the unnormalized intertwining operators

The positive-rank and rank-zero constructions apply to the given self-dual Haar measure.
See the paired Markdown for the proof of the existence statement.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory MeasureTheory.Measure

universe uF uV

/-- Waldspurger, Théorème IV.1.1, for unnormalized block intertwining operators of `GL_N`. -/
theorem unnormalizedPresentationExistence_proof : UnnormalizedPresentationExistence.{uF, uV} := by
  intro p hp F ψ ν N B π hπ σ
  let _ : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let _ : MeasurableSpace F.Carrier := borel F.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : ν.val.measure.IsAddHaarMeasure := ν.val.isAddHaar
  cases N with
  | zero => exact Unnormalized.exists_unnormalizedPresentation_zero F B σ π ν.val.measure
  | succ m => exact Unnormalized.exists_unnormalizedPresentation_positive F B σ π ν.val.measure hπ

end Langlands.NormalizedIntertwining
