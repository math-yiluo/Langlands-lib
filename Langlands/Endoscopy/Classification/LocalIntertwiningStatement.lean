import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Comparing the local operator sum with the shifted packet distribution -/

noncomputable section
namespace Langlands.Endoscopy.Classification

universe u v w i g r o a

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

/-- The unnormalized sum in the order of composition on p. 31. -/
def traceSum (z : p.Word) (f : B.S.Test (B.P x).group) : ℂ :=
  ∑ j : (B.packet p.residual).Occ,
    let c := (B.packet p.residual).toSupport j
    let A := Character.finiteRankIntegratedAction (B.group x).haar (R.ind p c) (R.adm p c) f
    let T := (R.selfMap p z c).toLinearMap
    FiniteRankEnd.trace ⟨T.comp A.val, A.property.comp_left T⟩

end PacketTable.Transfers.Operators

/-- Comparison in the presence of ECR2. The matched-test formula uses
support at the unshifted component. The last equivalence is on all tests. -/
def LocalIntertwiningStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) (x : Key K), D.ECR2 x →
    let d : ℂ := (B.C.kind (B.P x).group).index
    let characters := fun (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group) =>
      ∑ j : (B.packet x).Occ,
        B.sign x j (p.component z) * B.S.theta (B.P x).group ((B.packet x).label j) f
    (∀ (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group),
      d * R.value p z f = R.traceSum p z f ∧
      (B.S.Support (B.P x) (p.component z) f →
        let E := D.E x (p.component z + (B.P x).sArthur)
        ∀ h, E.Matches f h → d * E.value h = characters p z f)) ∧
    (R.ALIR x ↔ R.Compatible x ∧
      ∀ (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group),
        characters p z f = R.traceSum p z f)

end Langlands.Endoscopy.Classification
