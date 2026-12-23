import Langlands.Ngo.Local.SpringerLattice
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion

/-! # The reduced affine Springer fibre on a geometric disc -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- The geometric split case of Proposition 3.2.1. The Springer fibre is
closed in the Grassmannian and admits a projective exhaustion. For every
finite type presentation the reduction is a scheme locally of finite type. -/
def SpringerReductionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let F := affineSpringer p b ε a
    IsClosedImmersionOnAffines F.ι ∧
    (∃ M : IndSchemePresentation F.toFunctor, M.Projective ∧ M.FiniteType) ∧
    ∀ M : IndSchemePresentation F.toFunctor, M.FiniteType →
      M.HasBoundedNeighborhoods ∧ Nonempty M.Reduction ∧
      ∀ R : M.Reduction, Function.Bijective (R.points (CommAlgCat.of K K))

end Langlands.Ngo.Local
