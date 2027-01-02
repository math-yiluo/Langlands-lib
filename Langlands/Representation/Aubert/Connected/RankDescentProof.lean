import Langlands.Representation.Aubert.Connected.RankDescent
import Langlands.CategoryTheory.CounitDescentProof
import Langlands.Representation.Aubert.General.RationalRankGluing

/-! # Gluing prescribed comparisons on support ranks -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v uB vB uZ vZ

namespace Langlands.Aubert.General.RationalPointFamily.Connected

open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.CategoryTheory.AdjunctionLift

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

/-- Prescribed comparisons extend uniquely to finite length exactly when they
are natural on every map between induced objects within each support rank. -/
theorem rankDescent : RankDescentStatement.{u,v,uB,vB,uZ,vZ} := by
  intro k _ _ _ _ G _ T hG i ν hi hν C A j B _ I R adj faith Z _ _ F E _ _ _ _ cmp
  constructor
  · intro h
    -- The inclusion into all smooth representations reflects colimits.
    have col (t : ℕ) : PreservesFiniteColimits (j t) := by
      let s := (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι
      have : PreservesFiniteColimits (j t ⋙ s) :=
        rationalFiniteRank_preservesFiniteColimits.{u,v} hG i ν hi hν t
      exact preservesFiniteColimits_of_reflects_of_preserves (j t) s
    have lifts (t : ℕ) := (counitDescent (adj t) (cmp t)).2.mp (h t)
    unfold ExistsUnique at lifts
    choose a ha hu using lifts
    let β := rationalGlueRankIsos hG i ν hi hν F E a
    have hb (t : ℕ) : Functor.isoWhiskerLeft (j t) β = a t :=
      rationalGlueRankIsos_restrict hG i ν hi hν F E a t
    refine ⟨β, fun t => by rw [hb, ha], ?_⟩
    intro δ hd
    apply Iso.ext
    apply rationalRankNatTrans_ext hG i ν hi hν F E
    intro t
    exact congrArg Iso.hom ((hu t _ (hd t)).trans (hb t).symm)
  · rintro ⟨β, hb, _⟩ t
    rw [← hb t]
    intro Y W f
    exact β.hom.naturality ((j t).map f)

end Langlands.Aubert.General.RationalPointFamily.Connected
