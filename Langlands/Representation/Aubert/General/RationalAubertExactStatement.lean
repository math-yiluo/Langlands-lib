import Langlands.Representation.Aubert.General.RationalAubertRank

/-! # Exact connected Aubert duality on finite-length smooth representations -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

/-- The covariant functor of AGIKMS, Theorem B.2.3(1), on the finite-length
subcategory, with the comparison on each rank category and each support. -/
def RationalAubertExactStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) [LinearOrder (aubertRoots hG i ν)],
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let F := rationalAubertFunctor.{u,v} hG i ν hi hν
    let D := rationalAubertAction.{u,v} hG i ν hi hν
    D.Additive ∧ D.Linear ℂ ∧ D.Faithful ∧ SmoothRep.ExactOnFiniteLength D ∧
    SmoothRep.PreservesFiniteLengthShortExact F ∧
    (∀ X : aubertReps.{u,v} hG, X.IsIrreducible → (F.obj X).IsIrreducible) ∧
    (∀ t, Nonempty ((rationalAubertRank.{u,v} hG i ν hi hν t).ι ⋙ F ≅
      (rationalAubertRank.{u,v} hG i ν hi hν t).ι ⋙ rationalAubertRankFunctor hG i ν hi hν t)) ∧
    (∀ I, Nonempty ((rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ F ≅
      (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ canonicalRationalSharpFunctor hG i ν hi hν I))

end Langlands.Aubert.General.RationalPointFamily
