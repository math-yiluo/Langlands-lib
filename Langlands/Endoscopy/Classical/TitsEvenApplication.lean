import Langlands.Endoscopy.Classical.TitsApplication
import Langlands.Endoscopy.Classical.TitsEvenBased

/-! # Pinned products for the two even orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

/-- The pinned product law on all standard flags in SO and O,
including both components in the latter. -/
def ApplicationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d),
    (∀ s t q : StandardFlag m d,
      (frame m d r hr).Path (level s r) (level t r) (level q r)
        (standardParabolic F s) (standardParabolic F t) (standardParabolic F q) F.Carrier) ∧
    (∃ P : StandardFlag m d → Parabolic (fullPoints m d),
      ∀ s, (P s).P = fullP s ∧ (P s).M = fullM s ∧ (P s).N = fullN s) ∧
    ∀ (s t q : StandardFlag m d) (D E H : Parabolic (fullPoints m d)),
      D.M = fullM s → E.M = fullM t → H.M = fullM q →
      (fullFrame m d r hr).Path (fullLevel s r) (fullLevel t r) (fullLevel q r) D E H F.Carrier


end Langlands.Endoscopy.ClassicalTits.Even
