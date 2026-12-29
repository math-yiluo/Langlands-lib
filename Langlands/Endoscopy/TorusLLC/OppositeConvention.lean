import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.Family

/-! # Reversing reciprocity in the torus correspondence -/

namespace Langlands.Endoscopy.TorusLLC

/-- Arithmetic reciprocity inverts the geometric data, and simultaneous inversion
of reciprocity and characters preserves and reflects normalization. -/
theorem oppositeConvention : OppositeConventionStatement := by
  refine ⟨?_, ?_⟩
  · intro F _ _ _ _ r
    -- Both `arithmeticFiniteArtin_apply` and `Reciprocity.inv_apply` hold by definition.
    exact Iff.rfl
  · intro F _ _ _ W _ _ q r L
    refine ⟨IsNormalizedTorusLLC.inv, fun h => ?_⟩
    simpa only [Reciprocity.inv_inv, Correspondence.inv_inv] using h.inv

end Langlands.Endoscopy.TorusLLC
