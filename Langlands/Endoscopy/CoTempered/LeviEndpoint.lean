import Langlands.Endoscopy.CoTempered.LeviCycles
import Langlands.Endoscopy.Classification.LocalIndex

/-! # The paired Levi test with residual group O(0) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis
open scoped Classical
universe u v w i g r o a d b

set_option maxHeartbeats 1800000 in
/-- At the split orthogonal endpoint the lift stays unshifted. The row
index remains two even though the identity subgroup has index one. -/
def LeviEndpointStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} (F : R.LeviFactors p)
    (U : R.linear.Twists p), B.TrivialEndpoint → p.residual.G = Index.splitEven 0 →
    B.pointIndex (B.P p.residual).group = 1 ∧
    (B.C.kind (B.P p.residual).group).index = 2 ∧
    ∀ (w : p.Weyl) (s : A (B.P p.residual).I),
      (B.P p.residual).family.det s = 0 ∧
      (∀ h, B.S.Support (B.P p.residual) s h) ∧
      R.DetCompatible p w s 1 ∧
      (R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
        LeviCycles.Formula.{u,v,w,i,g,r,o,a,d,b} F U w s 1 → F.ProductIdentity U w s)

end Langlands.Endoscopy.CoTempered
