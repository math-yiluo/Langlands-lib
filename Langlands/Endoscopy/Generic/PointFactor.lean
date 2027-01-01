import Langlands.Endoscopy.Generic.TableInduction

/-! # Pure transfer at a split with a trivial connected factor -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis ECR
universe u v w i g r o a

/-- A supported test is a single tensor exactly when its two by two minors
vanish. This works for every supported test precisely in the point case,
where ECR2 already covers arbitrary supported products. -/
def PointFactorStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B.C} {s : A P.I}
    (D : Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s),
    let X := B.Y.group D.split.pos.param.group
    let Y := B.Y.group D.split.neg.param.group
    let supported := fun k : SchwartzBruhat (X.X × Y.X) =>
      ∀ z ∈ Function.support k, z.1 ∈ X.identity ∧ z.2 ∈ Y.identity
    let single := fun k : SchwartzBruhat (X.X × Y.X) =>
      ∃ t : D.Tests, k = SchwartzBruhat.tensor t.1.val t.2.val
    let point := Subsingleton X.identity ∨ Subsingleton Y.identity
    (∀ k, supported k → (single k ↔ ∀ x x' y y',
      k (x,y) * k (x',y') = k (x,y') * k (x',y))) ∧
    ((∀ k, supported k → single k) ↔ point) ∧
    (point → ∀ L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P,
      ProductECR B L D ↔ ECR2Statement L D)

end Langlands.Endoscopy.Generic
