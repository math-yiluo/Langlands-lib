import Langlands.Stabilization.Global.HeckeBlockPullback

/-! # Separating transferred classes on symmetric tests -/

namespace Langlands.Stabilization.Global
open HeckeBlockPullback

/-- A compatible pullback separates distinct class images and supplies the
separation field of a display for any finite set of level labels. -/
theorem heckeBlockPullback : HeckeBlockPullbackStatement := by
  intro F _ _ K _ _ _ A N Y Z R σ H T V U hc
  exact ⟨hc.separate, hc.display⟩

end Langlands.Stabilization.Global
