import Langlands.Ngo.Local.LatticeStageDescent
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionRepresentability

/-! # A scheme quotient by a lattice over a finite field -/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

/-- Given a separated quasi-compact étale orbit quotient after extending
scalars, the lattice quotient over the finite field is a reduced proper
scheme with affine neighborhoods of finite sets and a projective cover. -/
def LatticeSchemeDescentStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    {F : CommAlgCat.{u} k ⥤ Type v}
    (M : IndSchemePresentation (k := CommRingCat.of k) F), M.Projective →
    ∀ (R : M.Reduction) (G : CommGroupScheme (Spec (CommRingCat.of k)))
      [LocallyOfFiniteType G.X.hom] (L : DiscreteSubgroup k G)
      (a : SchemeAction G.toGrp R.X), HasQuasiCompactGeometricStabilizers k G a →
      ∀ (Y : Over (Spec (CommRingCat.of K))) [QuasiCompact Y.hom] [IsSeparated Y.hom],
        let P := Over.pullback (Spec.algebraMap k K)
        ∀ π : P.obj R.X ⟶ Y, Etale π.left → Surjective π.left →
          IsPullback (P.map (a.restrict L.incl).hom) (P.map (snd L.D.X R.X)) π π →
          ∃ (Q : Over (Spec (CommRingCat.of k))) (ρ : R.X ⟶ Q),
            IsReduced Q.left ∧ IsProper Q.hom ∧
            Langlands.AlgebraicGeometry.PointTopology.HasFiniteAffineNeighborhoods Q.left ∧
            IsOrbitQuotient L a ρ ∧ Etale ρ.left ∧ Surjective ρ.left ∧
            ∃ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ R.X),
              IsReduced Z.left ∧ IsProjectiveMorphism Z.hom ∧ IsClosedImmersion j.left ∧
              IsFinite (j ≫ ρ).left ∧ Surjective (j ≫ ρ).left

end Langlands.Ngo.Local
