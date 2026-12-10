import Langlands.BaseChange.Unitary.SimilitudeSatake
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-! # Topology and Haar measure for the local similitude model -/

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open MeasureTheory _root_.Topology

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The similitude points embed in a finite product of local-field matrix spaces. -/
instance : TotallyDisconnectedSpace C.G := by
  let : ∀ w : C.unitary.W, TotallyDisconnectedSpace (C.unitary.B w) := fun w => by
    let := HarmonicAnalysis.GeneralLocalField.t2Space (C.unitary.B w)
    let : NonarchimedeanRing (C.unitary.B w) := by
      convert! ValuativeRel.nonarchimedeanRing (C.unitary.B w) using 1
      exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation (C.unitary.B w))
    infer_instance
  let : TotallyDisconnectedSpace C.unitary.R := inferInstanceAs
    (TotallyDisconnectedSpace (∀ w : C.unitary.W, Fin n → Fin n → C.unitary.B w))
  let : TotallyDisconnectedSpace C.unitary.Rᵐᵒᵖ := MulOpposite.opHomeomorph.totallyDisconnectedSpace
  have he : IsEmbedding (Units.embedProduct C.unitary.R) := Units.isEmbedding_embedProduct
  exact (he.comp C.isClosedEmbedding_matrixUnit.isEmbedding).isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

/-- The hyperspecial volume-one measure is Haar for the model's Borel structure. -/
instance : C.normalizedHaar.IsHaarMeasure := by
  unfold normalizedHaar
  infer_instance

end Langlands.BaseChange.Unitary.SimilitudeModel
