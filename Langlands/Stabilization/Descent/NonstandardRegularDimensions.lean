import Langlands.Stabilization.Descent.NonstandardScaledMatching
import Langlands.Endoscopy.Weighted.ToralDeterminant

/-! # Uniform dimensions for the discriminant and the Lie centralizer -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Weighted Endoscopy.Nonstandard
open scoped Local GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

/-- On a regular toral class the determinant sees every signed root once.
The two dimensions used for rescaling can be read off globally. -/
def NonstandardRegularDimensionsStatement : Prop :=
  (∀ (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F]
    (A : DiagramPinned F K) (X : ToralPoint A.datum K), ToralRegular X →
    ∀ Y ∈ stableToralClass A.pin X,
      algebraMap F K (lieDiscriminant F Y) = X.rootProduct ∧
      Module.finrank F (A.lie ⧸ centralizerLie A Y) = Nat.card A.datum.I ∧
      Module.finrank F (centralizerLie A Y) + Nat.card A.datum.I = Module.finrank F A.lie) ∧
  ∀ (F : Type) [Field F] [NumberField F] (A : Pinned F) (v : Place F) (P : LocalPin v),
    TorusExtension A P →
    RegularDimensions P (Module.finrank F A.lie - Nat.card A.datum.I) (Nat.card A.datum.I)

end Langlands.Stabilization.Descent.Nonstandard
