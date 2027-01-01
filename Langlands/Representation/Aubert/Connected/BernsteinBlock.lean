import Langlands.Representation.Aubert.Connected.BernsteinInertia
import Langlands.Representation.Aubert.Connected.BernsteinComponent
import Langlands.Representation.Aubert.Connected.BernsteinFiniteness
import Langlands.Representation.Jacquet.StandardBernsteinFixedVectorReduction

/-! # Cohomological duality from a Bernstein component to its dual -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme CuspidalSupport SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- Vanishing and finite length in a fixed block, with the output block
specified by the involution on cuspidal data. -/
def RationalBernsteinBlockStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν),
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI : Smooth G.X.hom := hG.smooth
    haveI : T2Space k := BruhatTits.localField_t2Space k
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    haveI : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace k G
    haveI : NonarchimedeanGroup (rationalPoints G) := Plancherel.rationalPoints_nonarchimedeanGroup G
    let family := Jacquet.standardBernsteinFamily i ν hG hi hν
    ∃ δ, IsBernsteinDualityOnInertia.{u,max (u+1) v} i ν family δ ∧
      ∀ (s : BernsteinInertialClass.{u,max (u+1) v} i ν family) (X : aubertReps.{u,v} hG),
        X.HasFiniteLength → bernsteinBlockProperty.{u,max (u+1) v} i ν family s X →
        let d := rationalBernsteinDegree T (rationalBernsteinComponentSize i ν family s)
        let Y := (rationalRegularExt hG d).obj (op X)
        (∀ n : ℕ, n ≠ d → IsZero ((rationalRegularExt hG n).obj (op X))) ∧
          Y.HasFiniteLength ∧ bernsteinBlockProperty.{u,max (u+1) v} i ν family (δ s) Y

end Langlands.Aubert.General.RationalPointFamily
