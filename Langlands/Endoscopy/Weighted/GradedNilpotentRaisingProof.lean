import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.Endoscopy.Weighted.GradedNilpotentTransport
import Langlands.Endoscopy.Weighted.GradedAssociatedCocharacterProof

/-!
# Proof of the graded nilpotent raising statement

`gradedNilpotentRaising` proves `GradedNilpotentRaisingStatement` by applying the implication
`raising_of_associated : GradedAssociatedCocharacterStatement → GradedNilpotentRaisingStatement`
of the module `Langlands.Endoscopy.Weighted.GradedNilpotentTransport` to the theorem
`gradedAssociatedCocharacter` of the module
`Langlands.Endoscopy.Weighted.GradedAssociatedCocharacterProof`.
-/

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Raising a graded nilpotent orbit by an adapted cocharacter** (Waldspurger, *Endoscopie et
changement de caractéristique*, Lemmes 2.9.1, 2.9.2 and 2.10.2, over the residue field). A
nilpotent vector in a grade of a tame grading of a connected reductive group over a finite field
of good characteristic is conjugate under the connected fixed group to a vector of weight `2` for
a cocharacter of a prescribed maximal split torus of that group, and every perturbation in the
same grade of weights at least `3` is reached from it by the connected fixed group. -/
theorem gradedNilpotentRaising : GradedNilpotentRaisingStatement.{u} :=
  raising_of_associated gradedAssociatedCocharacter

end Langlands.Endoscopy.Weighted.GradedNilpotent
