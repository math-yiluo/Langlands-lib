import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.LocalFactor.CommonClosure
import Langlands.Representation.Category.FiniteIndexSemisimplicityStatement

/-! # Complete reducibility on the full nonarchimedean parameter groups -/

namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure

universe u

/-- The full actions of both kinds of local parameter are completely reducible. -/
def CompleteReducibilityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) (n : ℕ),
    (∀ φ : LRep nonarchimedean (weilSubgroup F E) n,
      (matrixObject φ.val).representation.IsSemisimpleRepresentation) ∧
    (∀ ψ : ARep nonarchimedean (weilSubgroup F E) n,
      (matrixObject ψ.val).representation.IsSemisimpleRepresentation)

end Langlands.Endoscopy.Parameter
