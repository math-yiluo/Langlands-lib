import Langlands.Endoscopy.Generic.EvenOrbit
import Langlands.Endoscopy.Tempered.EvenRegularStatement

/-! # Negative simple representatives for even orthogonal nilpotents -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal
universe v

/-- In the split coordinates associated to either choice of root of `d`,
the matrix is a linear combination of all negative simple vectors with
nonzero coefficients. -/
def EvenNegative {F : Type} [Field F] (m : ℕ) (d : Fˣ) (Y : Matrix (Index m) (Index m) F) : Prop :=
  ∀ (K : Type v) [Field K] [Algebra F K] [IsGalois F K] (r : K),
    r ^ 2 = algebraMap F K d.val →
    ∃ t : Simple m → K, (∀ i, t i ≠ 0) ∧
      changeBasis m r * Y.map (algebraMap F K) * (changeBasis m r)⁻¹ =
        ∑ i, t i • negativeSimple K i

/-- A regular even orthogonal nilpotent is conjugate to negative simple
form by a determinant-one isometry over the ground field. -/
def EvenPrincipalStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (d : Fˣ) (x : lieSpace m d),
    IsNilpotent x.val → x.val ^ (2*m) ≠ 0 →
    ∃ g : evenPoints m d, EvenNegative.{v} m d ((g.val⁻¹).val * x.val * g.val.val)

end Langlands.Endoscopy.Generic
