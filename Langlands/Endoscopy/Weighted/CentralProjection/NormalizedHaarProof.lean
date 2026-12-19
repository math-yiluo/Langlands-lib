import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedHaar
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedProductProof

/-! # Passing from the Haar normalizations to matched measures -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

universe u v w x y z

theorem normalizedHaar : NormalizedHaarStatement.{u,v,w,x,y,z} := by
  intro G H _ _ _ _ _ _ _ _ _ _ j T S a _ _ _ _ ν ν' hs h
  obtain ⟨d⟩ := h
  cases d with
  | mk closedT closedS R I k K G₀ Z₀ H₀ iso Z g zm h dg dz dh mg mz mh f hf ef i prod hi
      dt ds ht hs' X Y dx dy ez es et compat =>
    obtain ⟨P⟩ := normalizedProduct R I k K G₀ Z₀ H₀ iso G Z H g zm h dg dz dh mg mz mh f hf ef
      i j prod T S a hs hi dt ds X Y dx dy ez es et compat
    exact ⟨{ closedT := closedT, closedS := closedS, dg := dg, dh := dh, dt := dt, ds := ds,
             compatible := ht, compatible' := hs', product := P }⟩

end Langlands.Endoscopy.Weighted.CentralProjection
