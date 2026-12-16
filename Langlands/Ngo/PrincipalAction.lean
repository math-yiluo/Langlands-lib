import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.PrincipalConstruction
import Langlands.Algebra.GradedSl2

/-! # Principal action and uniqueness of the triple -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The lowering element of a homogeneous principal triple, with fallback zero
if there is no such triple. Under `GoodCharacteristic` existence and uniqueness
make the value independent of the choice. -/
def principalMinus : Additive (lieKernel G k) := by
  classical
  exact if h : ∃ f ∈ principalGrade p (-1), IsPrincipalTriple p (principalH p) f then
    h.choose else 0

/-- The height grading of the principal action, nilpotence and complete reducibility.
The natural subtraction gives exponent one for the empty root system. -/
def PrincipalGradingStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    let E := LieAlgebra.ad k _ (principalPlus p)
    let F := LieAlgebra.ad k _ (principalMinus p)
    let d := coxeterBound p.base - 1
    IsPrincipalTriple p (principalH p) (principalMinus p) ∧
    principalMinus p ∈ principalGrade p (-1) ∧
    Algebra.IsGradedSl2 (principalGrade p) E F d ∧
    E ^ (2 * d + 1) = 0 ∧
    Algebra.Sl2CompletelyReducible E F

/-- Uniqueness among all triples with the specified pinned sum, including
solutions without any homogeneity hypothesis on the lowering element. -/
def PrincipalTripleStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    (∃! hf : Additive (lieKernel G k) × Additive (lieKernel G k),
      IsPrincipalTriple p hf.1 hf.2) ∧
    ∀ h f, IsPrincipalTriple p h f ↔ h = principalH p ∧ f = principalMinus p

end Langlands.Ngo
