import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Reductive.Basic

/-! # Lie multiplicities of a relative root and its double -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme

/-- If the centralizer of the maximal split torus is a maximal torus, the
Lie weight of a multipliable relative root has twice the dimension of its double. -/
def MultipliableRelativeRootMultiplicityStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (S T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : S.toGrp ⟶ G) (_hi : IsMaximalSplitTorus i)
    (j : T.toGrp ⟶ G) (_hj : IsMaximalTorus j)
    (_hcent : torusCentralizer i = SubgroupFunctor.range j),
    haveI := hG.isAffineHom
    ∀ (a : characterLattice S) (_ha : a ∈ relativeRoots i)
      (_h2a : (2 : ℕ) • a ∈ relativeRoots i),
      Module.finrank k (weightSpace i a) = 2 * Module.finrank k (weightSpace i ((2 : ℕ) • a))

end Langlands.GroupScheme
