import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Lie.ElementCentralizer
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Contraction in the common centralizer of two homogeneous Lie elements -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- A Borel point fixing a toral element and a degree-one element admits a
polynomial path to the torus inside their common centralizer. -/
def JointCentralizerContractionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G) (t n : Additive (lieKernel G k)),
    t ∈ principalGrade p 0 → n ∈ principalGrade p 1 →
    ∀ g : Lie.AffinePoints G k, g ∈ (Dynamic.parabolic p.positiveGm).carrier _ →
      adjoint G k g t = t → adjoint G k g n = n →
      ∃ path : Lie.AffinePoints G (Polynomial k),
        path ∈ (Lie.elementCentralizer G t.toMul).carrier _ ∧
        path ∈ (Lie.elementCentralizer G n.toMul).carrier _ ∧
        Lie.affineMap G (Polynomial.aeval (1 : k)) path = g ∧
        ∃ z : Lie.AffinePoints p.torus.toGrp k,
          Lie.affineMap G (Polynomial.aeval (0 : k)) path = z ≫ p.inclusion.hom.hom

end Langlands.Ngo
