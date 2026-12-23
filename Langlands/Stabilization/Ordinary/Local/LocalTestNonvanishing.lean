import Langlands.Endoscopy.Global.LocalTests

/-! # Pointwise detection on a component with a nonzero test -/

open Langlands.Global Langlands.Endoscopy.Global

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- One nonzero value suffices for nonvanishing at any prescribed
point of the same component, with the same central and compact data. -/
def LocalTestNonvanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (i : H.I) (x y : (H.C i).points) (f : H.Test),
    H.eval i x f ≠ 0 → ∃ g : H.Test, H.eval i y g ≠ 0

end Langlands.Stabilization.Ordinary.Local
