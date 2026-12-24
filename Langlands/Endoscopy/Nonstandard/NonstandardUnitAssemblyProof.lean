import Langlands.Endoscopy.Nonstandard.UnitTransferReduction
import Langlands.Endoscopy.Nonstandard.TripleAssemblyProof

/-! # Assembling the nonstandard unit identity from stable sums, matched families and convergence -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted

/-- Waldspurger §4.10: the stable sum identity for the two hyperspecial
indicators, existence of matched families and convergence together give the
nonstandard unit identity, with the bound of the stable sum identity. -/
theorem nonstandardUnitAssembly : NonstandardUnitAssemblyStatement := by
  intro hS hM hC n
  obtain ⟨N, hN⟩ := hS n
  refine ⟨N, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
    X hX hXA hXB
  have hsum := hN T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
  exact ⟨hM T dg dh X hX hXA hXB, fun D E hDE =>
    ⟨hC dg X hX D f, hC dh _ ((T.toLeviTriple.toralRegular_lieMap_iff X).mp hX) E h,
      hsum X hX hXA hXB D E hDE⟩⟩

end Langlands.Endoscopy.Nonstandard
