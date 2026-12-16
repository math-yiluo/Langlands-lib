import Langlands.Ngo.ToralQuotient
import Langlands.GroupScheme.Reductive.RootDatum

/-! # Evaluating toral polynomial functions of `GL_r` at a diagonal matrix -/

noncomputable section

open AlgebraicGeometry

universe u v

namespace Langlands.Ngo.LinearSpringer

/-- The character lattice of the diagonal torus of `GL_r` over the field `k`. -/
abbrev diagonalCharacters (k : Type u) [Field k] (r : ℕ) :=
  GroupScheme.characterLattice
    (GroupScheme.splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift.{u} (Fin r)))

/-- Evaluation of polynomial functions on the diagonal toral Lie algebra of `GL_r` at the
diagonal matrix with entries `z`: the differential of the character with coordinates `m`
takes the value `∑ i, m i • z i`. -/
def diagonalEvaluation (k : Type u) [Field k] (r : ℕ) {S : Type v} [CommRing S]
    (z : Fin r → S) : toralAlgebra S (diagonalCharacters k r) →ₐ[S] S :=
  SymmetricAlgebra.lift (LinearMap.liftBaseChange S
    ((Fintype.linearCombination ℤ z).comp
      (GroupScheme.GeneralLinear.characterCoordEquiv (Fin r) k).toLinearMap))

end Langlands.Ngo.LinearSpringer
