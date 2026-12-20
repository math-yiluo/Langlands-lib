import Langlands.Endoscopy.Weighted.WeylUnitCentralizer
import Langlands.GroupScheme.Lie.SemisimpleCentralizerSmooth

/-! # Connected reductivity of the full centralizer of a toral Lie element -/

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

universe u

/-- A possibly singular toral vector with invertible Weyl order has connected
reductive schematic centralizer over the separably closed splitting field. -/
def ToralLieCentralizerStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), IsUnit (Nat.card p.rootDatum.weylGroup : K) →
    ∀ (ξ : lieKernel p.torus.toGrp K)
      (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] K), IsToralTangent ξ x →
    ∀ {H : GroupScheme (Spec (CommRingCat.of K))} (j : H ⟶ G),
      IsClosedSubgroup j →
      (Lie.elementCentralizer G (toralVector p ξ).toMul).IsRepresentedBy j →
      IsConnectedReductive H

end Langlands.Endoscopy.Weighted
