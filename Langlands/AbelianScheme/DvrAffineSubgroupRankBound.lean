import Langlands.AbelianScheme.Basic
import Langlands.AbelianScheme.Kernel
import Langlands.GroupScheme.DvrGenericAffinenessStatement

/-! # The dimension of an affine generic subgroup bounds the special affine rank from below -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- An affine closed generic subgroup that is geometrically smooth of dimension `d`
forces the kernel of a map to an abelian variety on any geometric fibre, if smooth
of dimension `t`, to satisfy `d ≤ t`. -/
def DvrAffineSubgroupRankBoundStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of R))),
    LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom → IsSeparated G.X.hom →
    ∀ (H : GroupScheme (Spec (CommRingCat.of K)))
      (j : H ⟶ (GroupScheme.baseChange (Spec.algebraMap R K)).obj G),
      IsClosedImmersion j.hom.hom.left → IsAffineHom H.X.hom →
      ∀ (L : Type u) [Field L] (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
        (d : ℕ), SmoothOfRelativeDimension d ((GroupScheme.baseChange b).obj H).X.hom →
        ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
          (A : AbelianScheme (Spec (CommRingCat.of k)))
          (q : (GroupScheme.baseChange s).obj G ⟶ A.toGrp) (t : ℕ),
          SmoothOfRelativeDimension t (GroupScheme.kernel q).X.hom → d ≤ t

end Langlands.AbelianScheme
