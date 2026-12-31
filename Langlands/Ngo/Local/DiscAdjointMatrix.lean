import Langlands.Ngo.ChevalleyRestriction
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A constant Gram matrix for the adjoint representation -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix

namespace Langlands.Ngo.Local

/-- In any natural finite coordinates a single perfect symmetric matrix
is preserved by all adjoint matrices and makes every adjoint differential
skew-adjoint, after extension to arbitrary coefficient algebras. -/
def DiscAdjointMatrixStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ {n : ℕ} (C : FiniteCoordinates G n),
      ∃ S : Matrix (Fin n) (Fin n) k, Sᵀ = S ∧ IsUnit S.det ∧
        ∀ (A : Type u) [CommRing A] [Algebra k A],
          let B := S.map (algebraMap k A)
          (∀ g : AffinePoints G A,
            let M := ((adjointRepresentation C).affineMatrix (.of k A) g).val
            Mᵀ * B * M = B) ∧
          ∀ Y : lieKernel G A,
            let D := (adjointRepresentation C).tangentMatrix A Y
            Dᵀ * B = -(B * D)

end Langlands.Ngo.Local
