import Langlands.Endoscopy.Classical.TitsBased
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Based Weyl representatives in even orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

/-- The connected Levi transporter modulo the connected Levi and the
transporter of pairs modulo the torus, in both ambient groups. -/
def BasedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s t : StandardFlag m d),
    (frame m d r hr).WeylRange (level s r) (level t r)
      (standardParabolic F s) (standardParabolic F t) ∧
    ∀ D E : Parabolic (fullPoints m d), D.M = fullM s → E.M = fullM t →
      (fullFrame m d r hr).WeylRange (fullLevel s r) (fullLevel t r) D E


end Langlands.Endoscopy.ClassicalTits.Even
