import Langlands.Endoscopy.Classification.LocalOrthogonalAubert
import Langlands.Endoscopy.Classification.LeviExpansion
import Langlands.Representation.Aubert.Twisted.NormalizedSupports

/-! # The index-two parabolics of ordered endoscopy -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet LocalGroup Aubert.Twisted
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a

namespace LocalGroup.ExtensionChart
variable {L : LocalGroup.{g}} (E : L.ExtensionChart.{g,r})
  {P : Type} {H : OpenSubgroup L.X} (C : Cuts.{g,max g r} L H P)

/-- On the identity component use all subsets of removed roots. -/
def InnerCuts : Prop :=
  letI := E.nonarch
  ∃ e : H = L.identity, ∃ t : P ≃ Finset E.Roots, ∀ p,
    C.rank p = E.data.z + (t p).card ∧
    ((e ▸ C : Cuts.{g,max g r} L L.identity P).cut p).P = E.data.P (t p) ∧
    ((e ▸ C : Cuts.{g,max g r} L L.identity P).cut p).M = E.data.M (t p) ∧
    ((e ▸ C : Cuts.{g,max g r} L L.identity P).cut p).U = E.data.U (t p)

/-- On the outside component use the full parabolics for invariant subsets.
The full Levi contains the chosen involution and the radical is connected. -/
def OuterCuts : Prop :=
  letI := E.nonarch
  letI := E.order
  (∀ x, x ∈ H) ∧ NonarchimedeanGroup L.X ∧
  ∃ t : P ≃ {s : Finset E.Roots // s.map E.data.F.a.toEmbedding = s}, ∀ p,
    C.rank p = E.data.zε + orbitCount E.data.F.a (t p).val ∧
    ∃ (M : Subgroup L.X) (R : IndexTwo.Parabolic L.identity M),
      E.data.D.ε ∈ M ∧
      R.P.subgroupOf L.identity.toSubgroup = E.data.P (t p).val ∧
      M.subgroupOf L.identity.toSubgroup = E.data.M (t p).val ∧
      R.U.subgroupOf L.identity.toSubgroup = E.data.U (t p).val ∧
      (∀ y : H.toSubgroup, y ∈ (C.cut p).P ↔ y.val ∈ R.P) ∧
      (∀ y : H.toSubgroup, y ∈ (C.cut p).M ↔ y.val ∈ M) ∧
      (∀ y : H.toSubgroup, y ∈ (C.cut p).U ↔ y.val ∈ R.U)

end LocalGroup.ExtensionChart

namespace PacketTable.GeometricOperators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {B : PacketTable.{u,v,w,i,g,max g (a+1) r,o} K}

/-- Full orthogonal standard cuts, including the single rank-zero term
on the identity component of the trivial group. -/
def OrthogonalCuts (T : B.GeometricOperators.{u,v,w,i,g,r,o,a} k)
    (x : Key K) (s : A (B.P x).I) (h : B.C.kind (B.P x).group = .evenO)
    {P : Type} (C : Cuts.{g,max g (a+1) r} (B.group x) (B.acting x s) P) : Prop :=
  if hp : 0 < (B.index (B.P x).group).degree then
    if s ∈ (B.P x).family.plus then (T.extension _ h hp).InnerCuts C
    else (T.extension _ h hp).OuterCuts C
  else s ∈ (B.P x).family.plus → Nonempty P ∧ Subsingleton P ∧ ∀ p, C.rank p = 0

end PacketTable.GeometricOperators

/-- The full orthogonal model comparison at an arbitrary ordered key. -/
def OrderedOrthogonalStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {B : PacketTable.{u,v,w,i,g,max g (a+1) r,o} K}
    (T : B.GeometricOperators.{u,v,w,i,g,r,o,a} k)
    (x : Key K) (s : A (B.P x).I) (h : B.C.kind (B.P x).group = .evenO)
    {P : Type} [Fintype P] (C : Cuts.{g,max g (a+1) r} (B.group x) (B.acting x s) P),
    T.OrthogonalCuts x s h C → T.operators.models.Induction x s C

end Langlands.Endoscopy.Classification
