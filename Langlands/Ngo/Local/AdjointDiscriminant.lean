import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The discriminant as a coefficient of the adjoint polynomial -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- On each affine test, the coefficient at the group rank of the characteristic
polynomial of the adjoint differential is the signed product of the roots. -/
def AdjointDiscriminantStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    IsCharacteristicMap p χ →
    ∀ {d : ℕ} (c : FiniteCoordinates G d) {A : Type u} [CommRing A] [Algebra k A]
      (Y : Additive (lieKernel G A)) (a : toralInvariants k p.rootDatum →ₐ[k] A),
      vectorPoints G A Y ≫ χ = toralBasePoints k p.rootDatum A a →
        ((adjointRepresentation c).tangentMatrix A Y.toMul).charpoly.coeff
          (Module.finrank ℤ (characterLattice p.torus)) =
          (-1 : A) ^ Nat.card p.rootIndex * a (rootDiscriminant k p.rootDatum)

end Langlands.Ngo.Local
