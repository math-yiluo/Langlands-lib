import Langlands.Endoscopy.CoTempered.DualSplitting
import Langlands.Endoscopy.CoTempered.MixedAubert
import Langlands.Endoscopy.CoTempered.MixedPairing

/-! # Aubert comparison of the mixed inductions by additive transport -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe t v k i g r o a
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x y : Key K} (p : B.Presentation x) {q : B.Presentation y} {H : q.Counts}
    (Q : MixedPairing.Comparison J q.residual p.residual)
    (E : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group)

/-- On each matching pair of inducing classes identify the image of the
whole induction and the images of the ranges of the inclusion maps. -/
def DualRows (S : R.Splitting q H) : Prop :=
  ∀ (b : q.Class) (c : p.Class), Q.dual b.val = c.val →
    Nonempty (DualImages (S b) (R.ind p c)
      (fun j => ((B.group x).model (E (H.label b.val j))).representation))
end MixedHead

/-- Transport the decomposition to the original side and read the resulting
comparison in the reverse direction for the mixed induction argument. -/
def MixedHeadDualStatement : Prop :=
  DualSplittingStatement.{g,max g r,r,o,t,v,k,i,o,a,0} → MixedPairingStatement.{t,v,k,i,g,r,o,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x y : Key K} {p : B.Presentation x} {q : B.Presentation y}
    {N : p.Counts} {H : q.Counts} (S : R.Splitting q H)
    (Q : MixedPairing.Comparison J q.residual p.residual)
    (E : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group),
    B.Paired q.residual → B.Paired p.residual → B.Independent p.residual → J.ECR2 p.residual →
    B.Independent x → R.Realizes p N → MixedHead.DualRows p Q E S →
    ∃ A : MixedAubert.Comparison p N q H,
      (∀ π, Q.dual (A.residual π) = π) ∧ (∀ π, E (A.ambient π) = π) ∧
      (∀ π, A.sign π = 1) ∧ ∀ c, A.scalar c = 1

#check MixedHeadDualStatement
end Langlands.Endoscopy.CoTempered
