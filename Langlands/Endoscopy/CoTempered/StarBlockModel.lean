import Langlands.Endoscopy.CoTempered.StarSummand

/-! # The paired maximal Levi model at the selected block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PairedExtension

universe u g r i o t v k a

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

/-- Equality of coordinates with the binary model. The last condition
identifies the full operator data, including the paired Levi extension. -/
structure IsBlockModel (one : p.t = 1) (j : Fin p.t) {G Y : LocalGroup.{g}}
    {τ : LocalGroup.Irr.{g,r} Y} (A : Model B p.residual G Y τ) : Prop where
  ambient : G = B.group x
  group : R.blockGroup p j = Y
  label : HEq (R.linear.rep (p.gl j)) τ
  parabolic : HEq A.P (R.blockModel p one j)
  lift : HEq A.w ((R.lift p p.flipAll.toWeyl).reindex (R.blockLevi p one j))
  operator : ∀ c, HEq (A.op c) (R.blockOp p one j p.flipAll c)

set_option maxHeartbeats 1300000 in
/-- Construction on the chosen GL chart and comparison with the operator
of the marked diagram on its actual inducing class. -/
def StarBlockModelStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    {X : StarData.{u,g,r,i,o}} (T : StarKeyData X B p)
    (Y : LocalGroup.{g}) (τ : LocalGroup.Irr.{g,r} Y),
    (SecondCountableTopology Y.X → SecondCountableTopology (B.group p.residual).X →
      R.blockGroup p T.j = Y → HEq (R.linear.rep (p.gl T.j)) τ →
      ∃ A : Model B p.residual X.ambient.group Y τ, IsBlockModel R p T.one T.j A) ∧
    ∀ A : Model B p.residual X.ambient.group Y τ, IsBlockModel R p T.one T.j A →
      ∀ (N : p.Counts) (y : N.Occ) (M : StarMaps X), StarAt R p N y T M →
        let c := (B.packet p.residual).toSupport T.inducingOcc
        X.I = A.inducing c ∧ HEq M.paired (A.paired c) ∧
        ∃ j : X.I.act.Equiv (A.inducing c).act, ∀ f, j (M.paired f) = A.paired c (j f)

end Langlands.Endoscopy.CoTempered
