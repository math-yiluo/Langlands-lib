import Langlands.Endoscopy.Classification.ComponentInduction
import Langlands.Endoscopy.Classification.ProvisionalPacket
import Langlands.Endoscopy.Classification.ResidualInduction
import Langlands.Endoscopy.Classification.LateStages
import Langlands.Endoscopy.ECR.ParabolicDescent
import Langlands.Endoscopy.Tempered.ResidualSpectrumStatement

/-! # Character tests and the mixed parameter step -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet ECR.Parabolic
open scoped Classical

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {x : Key K}

/-- Determinant twisting realized on both the models and the occurrences. -/
def EvenAction (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  B.C.kind (B.P x).group = .evenO →
    ∃ (χ : (B.group x).X →* ℂˣ) (d : B.S.DetTwist (B.P x).group),
      (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) ∧
      (∀ c : LocalGroup.Irr.{g,r} (B.group x),
        Nonempty (((B.group x).model (d.twist c)).representation.Equiv
          (twist χ ((B.group x).model c).representation))) ∧ Nonempty (B.Action x d)

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- Tests for a proposed function of the full representatives. The right hand
side can be computed before identifying the packet at the target. -/
structure MixedTests (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = F 0 h.val
  ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ (n : ℕ) (h : Fin n → (D.E x s).Tests),
    MatchesSum (D.E x s) f h → ∑ j, (D.E x s).value (h j) = F s f
  descent : ∀ p : B.Presentation x, R.Descent p ∧ Nonempty (R.Lists p)
  intertwining : ∀ (p : B.Presentation x) (z : p.Word) f,
    let s := p.component z + (B.P x).sArthur
    B.S.Support (B.P x) s f → ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests),
      MatchesSum (D.E x s) f h ∧ ∑ j, (D.E x s).value (h j) = R.value p z f
  even : B.C.kind (B.P x).group = .evenO →
    0 < x.G.degree ∧ (B.group x).haar.Regular ∧ (B.P x).family.det (Packet.z (B.P x).I) = 0 ∧
    (∀ s f, B.S.OnComponent ((B.P x).family.det s + 1) f → F s f = 0) ∧
    ∀ (p : B.Presentation x) (z : p.Word) f,
      B.S.OnComponent ((B.P x).family.det (p.component z) + 1) f → R.value p z f = 0

/-- The finite coefficients come from auxiliary isolation. -/
def IsolatedRow (x : Key K) : Prop :=
  ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ R.MixedTests x Z.normalized

/-- The table must use the packet given by the marking construction.
The trace determines the marked packet independently of the choice. -/
def InducedRow (p : B.ProperInduction x) : Prop :=
  ∃ (P : ParabolicModel (B.group x).X (p.Levi R.linear))
    (M : B.ComponentAction x p.residual p.keep (p.ind R.linear P)),
    P.Normalized (B.group x) ∧ R.MixedTests x M.value ∧
      ∀ d : M.Marking, d.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)

end Transfers.Operators
end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- The proper branch may use the relations at the residual key. -/
def MixedRow (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let x := G.key ψ
  let R := L.ops G.extension
  (B.DistinctGood x → R.IsolatedRow x) ∧
    (¬ B.DistinctGood x → B.PairRemoval x ∧ ∀ p : B.ProperInduction x, p.t = 1 →
      L.Relations p.residual.G p.residual.ψ → R.InducedRow p)

/-- Input before the late stages. The earlier comparisons can be used to
supply the mixed rows. -/
def MixedInput (G : Index (Quadratic W)) : Prop :=
  (L.claims C).SmallerPackets G → C.restricted G →
    (∀ ψ, G.Tempered ψ → L.Relations G ψ) → (L.claims C).CoRelations G →
      ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → L.MixedRow G ψ

/-- The general field of the degree induction at one index. -/
def General (G : Index (Quadratic W)) : Prop :=
  let A := L.claims C
  A.Below G → C.restricted G → A.TemperedStage G → A.CoStage G → A.CoRelations G →
    ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → A.Relations G ψ

end LocalSystem

/-- All steps except the one for mixed parameters. -/
structure Claims.OtherSteps (A : Claims W) : Prop where
  restricted : ∀ G, A.Below G → A.restrictedComparison G
  tempered : ∀ G, A.Below G → A.restrictedComparison G → A.TemperedStage G
  co : ∀ G, A.Hypothesis1104 G → A.LeviPackets G → A.Hypothesis511 G → A.CoStage G
  prepare : ∀ G, A.Hypothesis1104 G → A.CoStage G → A.BridgeInputs G
  bridge : ∀ G, A.Hypothesis1104 G → A.CoStage G → A.BridgeInputs G → A.CoRelations G
  late : ∀ G, A.Below G → A.AllParameters G → A.unitarityInput G
  unitarity : ∀ G, A.Below G → A.AllParameters G → A.unitarityInput G → A.UnitaryStage G
  finalComparison : ∀ G, A.Below G → A.restrictedComparison G → A.AllParameters G →
    A.UnitaryStage G → A.spectral G

/-- Common tests give actual relations, even determinant action and
independence of the choice of spectral realization. -/
def GeneralStepStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) (x : Key K) (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ),
    R.MixedTests x F → (∀ s f, B.S.distribution (B.P x) (B.packet x) s f = F s f) →
    D.ECR1 x ∧ D.ECR2 x ∧ R.ALIR x ∧ B.EvenAction x ∧
      ∀ (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
        (F' : A (B.P x).I → B.S.Test (B.P x).group → ℂ),
        R.MixedTests x F' → (∀ s f, B.S.distribution (B.P x) Q s f = F' s f) →
        Q.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W),
    let A := L.claims C
    (∀ G, L.MixedInput C G → L.General C G) ∧
    (∀ G, L.MixedInput C G → A.SmallerPackets G → C.restricted G →
      (∀ ψ, G.Tempered ψ → L.Relations G ψ) → A.CoRelations G →
      A.AllParameters G ∧ ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
        (L.table G.extension).EvenAction (G.key ψ) ∧
        (¬ (L.table G.extension).DistinctGood (G.key ψ) →
          (L.ops G.extension).NormalizedInduction (G.key ψ))) ∧
    (L.MixedInput C (Index.oddSO 2) → A.SmallerPackets (Index.oddSO 2) →
      C.restricted (Index.oddSO 2) → A.TemperedStage (Index.oddSO 2) → A.CoRelations (Index.oddSO 2) →
      L.Relations (Index.oddSO 2) (Index.mixedPlane W)) ∧
    ∀ T : ∀ G : Index (Quadratic W), G.Param → Prop,
      let A' := { A with temperedMembers := T }
      (∀ G, L.MixedInput C G) → A'.OtherSteps → A'.Steps ∧ ∀ G, A'.Conclusion G

end Langlands.Endoscopy.Classification
