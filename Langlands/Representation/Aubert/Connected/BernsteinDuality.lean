import Langlands.Representation.Aubert.Connected.BernsteinAction

/-! # Natural biduality for regular Ext on finite length -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- An adjoint equivalence with both directions given by the glued regular Ext
functor, with the appropriate opposites. -/
def RationalBernsteinDualityStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (hfin : RationalRegularExtFiniteLength.{u,v} hG),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let B := rationalBernsteinAction hG i hi hfin
    B.IsEquivalence ∧ ∃ a : B.rightOp ⊣ B, IsIso a.unit ∧ IsIso a.counit

end Langlands.Aubert.General.RationalPointFamily
