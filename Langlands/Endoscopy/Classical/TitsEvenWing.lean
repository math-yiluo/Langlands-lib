import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # Wing charts in one fixed splitting of the even orthogonal group -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open Tempered
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

/-- Changing the splitting root acts by the diagram involution on the prescribed
matrices. Wing charts therefore describe the action in a fixed splitting even
when the source wing maps to the opposite root. At the last cut the same charts
can also be used after erasing the wing. -/
def WingStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d),
    (∀ (a : Signed (m + 1)) (g : fullPoints m d),
      (fullFrame m d r hr).read g = matrix .even K a ↔
      (fullFrame m d (-r) (by rw [neg_sq, hr])).read g =
        matrix .even K ((swapLast (m + 1)).comp (a.comp (swapLast (m + 1))))) ∧
    (∀ s : StandardFlag m d, s.cuts.last = m →
      (standardParabolic F s).M = (standardParabolic F s.eraseWing).M ∧
        fullM s = fullM s.eraseWing) ∧
    ∀ (c c' : Cuts m) (w w' : {w : F.Carrier // w ^ 2 = d.val}),
      ∀ es, IsEvenWingChart F c w es → ∀ et, IsEvenWingChart F c' w' et →
      ∀ (B : BlockMap c.finish c'.finish) (a : Signed (m + 1)),
        Corresponds B 0 ((turn (⟨c', some w'⟩ : StandardFlag m d) r).comp
          (a.comp (turn (⟨c, some w⟩ : StandardFlag m d) r))) →
        ∀ g : fullPoints m d, (fullFrame m d r hr).read g = matrix .even K a →
          WingConjugates F es et B g.val


end Langlands.Endoscopy.ClassicalTits.Even
