import Langlands.Endoscopy.Classical.TitsEvenFull

noncomputable section
namespace Langlands.Endoscopy.Tempered
open ClassicalTits EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField

universe u

/-- An isometry commuting with the connected standard Levi preserves orientation,
including when the final binary plane is anisotropic. -/
def EvenCentralizerStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    (s : EvenOrthogonal.StandardFlag m d) (g : Even.fullPoints m d),
    (∀ z : (standardParabolic F s).M, Commute g.val z.val.val) → g ∈ Even.special m d

end Langlands.Endoscopy.Tempered
