import Langlands.Endoscopy.Classical.TitsBased
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # Rational transporters of standard unitary Borel pairs -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- The unitary transporters modulo the connected Levi and modulo the torus. -/
def ClassificationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (b : SplitBC.Family) (n : ℕ) (c d : Cuts n),
    (frame F E b n).WeylRange (level b c) (level b d)
      (QuasiSplitUnitary.standardParabolic F E b c) (QuasiSplitUnitary.standardParabolic F E b d)

end Langlands.Endoscopy.ClassicalTits.Unitary
