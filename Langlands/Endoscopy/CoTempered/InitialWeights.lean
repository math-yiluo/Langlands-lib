import Langlands.Endoscopy.Parameter.WeilArthurBlock
import Langlands.Endoscopy.Parameter.ArthurColumns

/-! # Intersections of infinitesimal weight strings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure
open scoped Classical
universe u

/-- A common infinitesimal constituent detects both the Weil class and
the parity of the length for blocks with trivial Deligne action. -/
def InitialWeightsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n m' n' : ℕ+} (X : WeilArthurBlock F E m n) (Y : WeilArthurBlock F E m' n'),
    (∀ z, X.φ.val (1,z) = 1) → (∀ z, Y.φ.val (1,z) = 1) →
    ∀ ρ ∈ infinitesimalClasses (aClassOf X.A), ρ ∈ infinitesimalClasses (aClassOf Y.A) →
      X.base = Y.base ∧ n.val % 2 = n'.val % 2

end Langlands.Endoscopy.CoTempered
