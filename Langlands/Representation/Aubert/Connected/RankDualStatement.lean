import Langlands.Representation.Aubert.Twisted.RankFaceIso
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient

/-! # The smooth dual and support size -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

/-- Every finite-length rank stratum is preserved by smooth contragredience. -/
def RankDualStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    ∀ (hν : IsGenericCocharacter i ν) (t : ℕ) (X : aubertReps.{u,v} hG)
      (hX : rationalFiniteRank.{u,v} hG i ν hi hν t X),
      rationalFiniteRank.{u,v} hG i ν hi hν t
        (((rationalFiniteLengthContragredient.{u,max (u+1) v} hG).obj
          (Opposite.op ⟨X, hX.1⟩)).obj)

end Langlands.Aubert.General.RationalPointFamily.Connected
