import Langlands.Stabilization.Descent.NonstandardScaledMatching

/-! # Coverage and convergence for rescaled nonstandard rows -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local

/-- With the regular dimensions fixed, changing the scalar in the
nonstandard map preserves the existence and convergence of measured rows. -/
def NonstandardRowsScaleStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A B : LocalPin v)
    (T T' : Triple A B) (q : ℚ), q ≠ 0 → Scaled T T' q →
    ∀ (dg : AmbientHaar A) (dh : AmbientHaar B) (k d : ℕ), RegularDimensions B k d →
      (Data T dg dh ↔ Data T' dg dh)

end Langlands.Stabilization.Descent.Nonstandard
