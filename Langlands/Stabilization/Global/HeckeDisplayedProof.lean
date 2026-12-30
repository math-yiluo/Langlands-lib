import Langlands.Stabilization.Global.HeckeDisplayed

/-! # Finite expansion of the radius forms on displayed spectral pairs -/

set_option autoImplicit false

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe v w

/-- The same radius forms on the full Hecke space admit a finite expansion
on every display, with uniform support on each bounded set of level tests. -/
theorem heckeDisplayed : HeckeDisplayedStatement.{v,w} := by
  intro hbi hs hc ht hu hl hr F _ _ X _ _ T K ram I C e he S N d hd
  obtain ⟨L, P, hL, hP, hsum⟩ := hbi ht hu hl hr S N d hd X.D.space e he
  refine ⟨L, hL, ?_⟩
  intro V U t
  refine HeckeDisplayed.at_shell e N U t he C hd hs hc (L t) (P V) (hP V) ?_
  intro f
  have h := hsum V U.contains (includeLevel f) (HeckeConvolution.left_fixed e he C.level f)
  exact (h.2 t).2

end Langlands.Stabilization.Global
