import Langlands.Endoscopy.CoTempered.MixedSourceRays
import Langlands.Endoscopy.CoTempered.MixedSourceOrientation

/-! # Principal transfer for a mixed source key -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open TwistedAubert Aubert.ActualCutComplex MixedSourceLevis MixedComparisonKeys
universe u v w i g r o a b d

set_option maxHeartbeats 2400000 in
/-- The self-reflected cuts have block Levi charts. For any such choice the
ordinary component-zero induction identity, length and orientation data, and
a replete presentation with the indicated ray geometry give the Levi
comparisons and principal transfer. -/
def MixedSourcePrincipalStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    {x y : Key K} {β : ℂ} (X : KeyChange.{g,max g r,i,o,u,v,w,a,b,d} D H x y β),
    Function.Involutive (D.gl x).twist →
    let Y := X.Y.atSource X.groupIndex
    Nonempty (∀ s, reflect s = s → CutLevi Y s) ∧
    ∀ (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
      (M : B.Models) (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
      (P : ∀ s, reflect s = s → CutLevi Y s) (rows : D.PrincipalRows x),
      M.Induction x 0 Z.ambient →
      (∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
        (induced (Z.ordinaryChart e q) π).HasFiniteLength) →
      (∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
        Oriented (B.group x) (induced (Z.ordinaryChart e q) π)
          (induced (Z.ordinaryChart e (mate x.G q)) π)) →
      D.PresentsRows x rows → Replete rows → (ofRows F Z e P rows).Rays F →
      X.HasSourceLevis.{b,d,u,v,w,i,g,max g r,o,a,max g b} (B.duality M) ∧
      D.PrincipalAubert x (B.duality M) (D.L x).extendedTheta X.twisted

#check MixedSourcePrincipalStatement
end Langlands.Endoscopy.CoTempered
