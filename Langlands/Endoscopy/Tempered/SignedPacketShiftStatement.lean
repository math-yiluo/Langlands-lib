import Langlands.Endoscopy.Tempered.SignedRestrictionTraceStatement
import Langlands.Endoscopy.Tempered.ShiftedRealizationStatement
import Langlands.Endoscopy.CoTempered.PacketStage

/-! # The two factors of a packet action at the corrected representative -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification GenericIntertwining Whittaker InducedWhittaker
open CoTempered PacketCoordinates
open scoped Classical

universe u v w i g r o a j t q f k

set_option maxHeartbeats 2400000 in
/-- The shift on a packet word is the residual involution in the Levi. Identify
both the extension and the normalized section values in the generic model. -/
def SignedPacketShiftStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})
    {B : PacketCoordinates P.B} {L : B.Row P.p.residual} {M : B.Row P.x}
    (T : PacketCoordinates.Action P.R P.p) (J : LiftData L M T),
    let n := P.p.word P.z
    J.shift n.1.toAdd = (P.R.model P.p).lift (1, S.ε) →
    S.corrected = (P.R.lift P.p P.z.toWeyl).rep * (J.shift n.1.toAdd : (P.B.group P.x).X) ∧
    ∀ c : P.p.Class,
      let π := P.R.linear.inducing P.p c
      (J.extension c n).toLinearMap = P.R.shifted P.p P.z.toWeyl P.z.s₀ S.ε c ∧
      (∀ ω : functionals (S.A.prod S.N₀) (character S.α S.ξ) π,
        ω.val.comp (J.extension c n).toLinearMap = ω.val) ∧
      ∀ Z : P.R.GenericRealization P.p c,
        let τ := Z.model.rep π
        let C := Z.model.toD (Z.model.rep_levi π)
        ∃ u : Lift Z.model.D Z.model.D, u.rep = S.corrected ∧
          ∃ A : (u.act τ).Equiv τ, A.toLinearMap = (J.extension c n).toLinearMap ∧
            let N := u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)
            (∀ f y, Z.model.D.eval (u.act τ) (N (C f)) y = J.raw c n f y) ∧
            ∀ f, u.selfMap τ N A (C f) = C (T.act c n f)

end Langlands.Endoscopy.Tempered
