import Langlands.GroupScheme.ConnectedFamilies
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Reductive.Semisimple

/-! # Connected families from partial simple-root kernels to the centre -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Inside a subgroup functor containing all cocharacters annihilated by
a subset of the simple roots, every torus point of the subgroup killed by
these roots can be joined to a central point. -/
def SimpleRootKernelPathsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (S : Set p.base.support) (F : SubgroupFunctor G),
    (∀ ν : cocharacterLattice p.torus, (∀ a ∈ S, latticePairing p.torus
      (p.rootDatum.root a) ν = 0) →
      (CommGroupScheme.groupHom ν).hom.hom ≫ p.inclusion.hom.hom ∈ F.carrier _) →
    ∀ t : Lie.AffinePoints p.torus.toGrp k,
      t ≫ p.inclusion.hom.hom ∈ F.carrier _ →
      (∀ a ∈ S, t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1) →
      ∃ z : Lie.AffinePoints G k, z ∈ (center G).carrier _ ∧
        F.JoinedByFamilies (t ≫ p.inclusion.hom.hom) z

end Langlands.GroupScheme

#check Langlands.GroupScheme.SimpleRootKernelPathsStatement
#print axioms Langlands.GroupScheme.SimpleRootKernelPathsStatement
