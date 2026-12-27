import Langlands.Endoscopy.CoTempered.LeviProduct

/-! # Signed product comparison with repeated inducing classes -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Tempered
open scoped Classical
universe u v w i g r o a

/-- A matched nonzero GL transfer at the Arthur component prevents cancellation
of the Arthur weights in each class. Thus the matches for a general Weyl
word give the signed product identity without a fiberwise pairing hypothesis. -/
def MixedLeviProductStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (F : R.LeviFactors p)
    (U : R.linear.Twists p), R.SignedLifts p U → D.ECR2 p.residual →
    (∀ w s, ∃ ε, ResidualComponent B p.residual s ε ∧ Nonempty (LeviProduct.Matching F w s ε U)) →
    ∀ w s, F.ProductIdentity U w s

#check MixedLeviProductStatement
end Langlands.Endoscopy.CoTempered
