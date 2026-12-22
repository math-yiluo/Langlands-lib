import Langlands.Endoscopy.Nonstandard.TripleSumTransfer
import Langlands.Endoscopy.Weighted.PairedToralLabelProof

/-! # Assembling nonstandard transfer from stable sums, matched families and convergence -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A B : DiagramPinned F K}

/-- The toral comparison of a triple preserves regularity: root hyperplanes
correspond under the matching of root lines. -/
theorem LeviTriple.toralRegular_lieMap_iff [CharZero K] (T : LeviTriple A B)
    (X : ToralPoint A.datum K) : ToralRegular X ↔ ToralRegular (T.lieMap X) := by
  obtain ⟨σ, hσ⟩ := exists_matching_lines T.j
  unfold ToralRegular
  rw [σ.surjective.forall]
  exact forall_congr' fun j =>
    not_congr (toralTransport_zero_iff (DiagramCartanProof.toralUnits T.j K) X (hσ j))

/-- Stable sum matching in both directions, existence of matched families and
convergence together give `TripleTransferStatement`. -/
theorem tripleAssembly : TripleAssemblyStatement := by
  intro hS hM hC F K _ _ _ _ _ _ _ _ _ A B T dg dh
  obtain ⟨hfh, hhf⟩ := hS T dg dh
  refine ⟨fun f => ?_, fun h => ?_⟩
  · obtain ⟨h, hh⟩ := hfh f
    exact ⟨h, fun X hX hA hB => ⟨hM T dg dh X hX hA hB, fun D E hDE =>
      ⟨hC dg X hX D f, hC dh _ ((T.toLeviTriple.toralRegular_lieMap_iff X).mp hX) E h,
        hh X hX hA hB D E hDE⟩⟩⟩
  · obtain ⟨f, hf⟩ := hhf h
    exact ⟨f, fun X hX hA hB => ⟨hM T dg dh X hX hA hB, fun D E hDE =>
      ⟨hC dg X hX D f, hC dh _ ((T.toLeviTriple.toralRegular_lieMap_iff X).mp hX) E h,
        hf X hX hA hB D E hDE⟩⟩⟩

end Langlands.Endoscopy.Nonstandard
