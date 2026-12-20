import Langlands.Endoscopy.CoTempered.StandardParameter
import Langlands.Endoscopy.Parameter.WeilConstituents
import Mathlib.RepresentationTheory.Semisimple

/-! # Realizing multisets of L-parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u

/-- The sum exists in the prescribed degree. Under complete reducibility its
character determines whether a representation realizes the multiset. -/
def ParameterSumStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (m : Multiset (Piece F E)) (n : ℕ),
    ((∃ φ : LRep nonarchimedean (weilSubgroup F E) n, Realizes φ m) ↔
      (m.map Sigma.fst).sum = n) ∧
    ((∀ {b : ℕ} (σ : LRep nonarchimedean (weilSubgroup F E) b),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) →
      ∀ φ : LRep nonarchimedean (weilSubgroup F E) n, Realizes φ m ↔
        ∀ w, character φ w = (m.map fun x => character x.2 w).sum)

end Langlands.Endoscopy.CoTempered
