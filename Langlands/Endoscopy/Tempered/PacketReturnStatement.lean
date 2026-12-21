import Langlands.Endoscopy.Tempered.InducedLabelsStatement

/-! # Comparing presentations and returning to the packet on all tests -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K}

/-- Identify the residual occurrences with the target occurrences for the identity
parabolic. The presentation may still reorder the good blocks. -/
def identify (B : PacketTable.{u,v,w,i,g,r,o} K) {y x : Key K} (e : y = x) :
    (B.packet y).Occ → (B.packet x).Occ := by
  subst y
  exact id

/-- For each component generator, compare two lifts along an intertwiner of
induced representations. The map has to intertwine the operators on all sections
and be nonzero on the specified summand. -/
def Compare (p q : B.Presentation x) (N : p.Counts) (M : q.Counts) (S : R.Splitting p N) : Prop :=
  ∀ (j : N.Occ) (k : (B.P x).I),
    let l := M.matchOcc.symm (N.matchOcc j)
    let c := (B.packet p.residual).toSupport j.1
    let d := (B.packet q.residual).toSupport l.1
    ∃ (m : p.Normalizer) (n : q.Normalizer) (F : (R.ind p c).IntertwiningMap (R.ind q d)),
      (p.componentHom m).toAdd = (B.P x).family.gen k ∧
      (q.componentHom n).toAdd = (B.P x).family.gen k ∧
      (∀ f, F (R.pairedOp p c m f) = R.pairedOp q d n (F f)) ∧
      ∃ y, F ((S c).inc j.2 y) ≠ 0

/-- Induction data before assigning the target character. If there is a proper
presentation, the distinguished one is also proper. -/
structure Presentations (q : B.Presentation x) where
  counts : ∀ p : B.Presentation x, p.Counts
  free : ∀ p, (counts p).MultiplicityFree
  split : ∀ p, R.Splitting p (counts p)
  laws : ∀ p : B.Presentation x, Laws R p
  proper : ∀ p : B.Presentation x, 0 < p.t → 0 < q.t
  compare : ∀ p : B.Presentation x, 0 < p.t → Compare R p q (counts p) (counts q) (split p)
  empty : ∀ (p : B.Presentation x) (h : p.t = 0) (j : (counts p).Occ),
    (counts p).matchOcc j = identify B (p.empty h) j.1

/-- The supported, matched-test conclusion at a single word. -/
def Supported (p : B.Presentation x) (z : p.Word) : Prop :=
  let s := p.component z + (B.P x).sArthur
  ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h → (D.E x s).value h = R.value p z f

end InducedLabels

open InducedLabels

/-- The common labels give the packet formula on the entire test space. Only
the final implication uses the supported endoscopic comparisons. -/
def PacketReturnStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (q : B.Presentation x) (A : Presentations R q),
    ∃! ℓ, Labels R q (A.counts q) ℓ ∧
      (∀ p : B.Presentation x, 0 < p.t → Labels R p (A.counts p) ℓ) ∧
      (q.t = 0 → ℓ = (B.packet x).pairing) ∧
      (ℓ = (B.packet x).pairing →
        (∀ p, R.Realizes p (A.counts p) ∧ R.Acts p (A.counts p)) ∧
        R.Compatible x ∧
        (∀ (p : B.Presentation x) (z : p.Word) f,
          B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f = R.value p z f) ∧
        ((∀ (p : B.Presentation x) z, Supported R p z) → R.ALIR x))

end Langlands.Endoscopy.Tempered
