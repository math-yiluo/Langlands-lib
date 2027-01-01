import Langlands.Representation.Aubert.Connected.BernsteinDegree
import Langlands.Representation.Aubert.Connected.BernsteinFiniteness
import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # Regular Ext concentrated in the support degree -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- All regular Ext degrees other than the support degree vanish, and that
degree lies in the same finite-length rank stratum. -/
def RationalBernsteinConcentrationStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) (t : ℕ),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let P := rationalFiniteRank.{u,v} hG i ν hi hν t
    ∀ X : aubertReps.{u,v} hG, P X →
      (∀ n : ℕ, n ≠ rationalBernsteinDegree T t → IsZero ((rationalRegularExt hG n).obj (op X))) ∧
      P ((rationalRegularExt hG (rationalBernsteinDegree T t)).obj (op X))

end Langlands.Aubert.General.RationalPointFamily
