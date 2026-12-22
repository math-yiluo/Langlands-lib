import Langlands.Endoscopy.CoTempered.MixedDiagonalRows

/-! # The tempered terminal sign for Arthur rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
universe u t l

/-- AGIKMS Proposition 4.1.3 on `GL_N(E)`, in the form used by the mixed comparison. For
every choice of row data `r` and every tempered family `Y` with common parity and positive
block dimensions, the actual Aubert complex of the Arthur row of `Y` with the pinned twist
has the terminal sign `MixedCross.sign r.lift Y` on the Arthur row of the swapped family. -/
def MixedTemperedSignStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : MixedOperators.RowContext.{u,t,l} F E), r.TemperedComparison

end Langlands.Endoscopy.CoTempered
