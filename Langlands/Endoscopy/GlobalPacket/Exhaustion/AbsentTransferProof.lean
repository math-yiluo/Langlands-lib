import Langlands.Endoscopy.GlobalPacket.Exhaustion.AbsentTransfer

/-! # Empty lift sets and the support of a class row -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5800
open scoped CategoryTheory.MonObj Classical
open MulAction

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r g d w m n k

private def absentOrbits {J : Type} {C : Type d} [IsEmpty C]
    {Γ : Type g} [AddCommGroup Γ] (O : J → Type m) [∀ e, Group (O e)] [∀ e, Finite (O e)]
    (order : J → ℕ) : EllipticOrbits.{m,n} J C Γ := by
  letI acts : ∀ e, MulAction (O e) (ULift.{n} Empty) := fun _ => {
    smul := fun _ a => a
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  letI : IsEmpty (Σ e, orbitRel.Quotient (O e) (ULift.{n} Empty)) :=
    ⟨fun a => isEmptyElim (Quotient.out a.2)⟩
  exact {
    Outer := O
    Lift := fun _ => ULift.{n} Empty
    index := Equiv.equivOfIsEmpty _ _
    center := order
    parts := fun _ a => isEmptyElim a
    proj := fun _ a => isEmptyElim a
    image := fun _ a => isEmptyElim a
    kernel := fun _ a => isEmptyElim a }

private def awayEmbedding {α β : Type} (q : α → β) (c : β) :
    ULift.{k} {i : α // q i ≠ c} ↪ α where
  toFun i := i.down.val
  inj' := fun _ _ h => ULift.down_injective (Subtype.ext h)

private def awayLabels {α β : Type} (q : α → β) (c : β) :
    StableLabels.{n,k} q c (ULift.{n} Empty) := by
  letI : IsEmpty {i // (q ((awayEmbedding.{k} q c) i)) = c} :=
    ⟨fun i => i.val.down.property i.property⟩
  exact ⟨_, awayEmbedding.{k} q c, Equiv.equivOfIsEmpty _ _⟩

private theorem awayRow {α β : Type} (q : α → β) (c : β) (b : α →₀ ℂ)
    (hb : ∀ i ∈ b.support, q i ≠ c) :
    ∃ a, b = Finsupp.mapDomain (awayLabels.{n,k} q c).label a := by
  let e := awayEmbedding.{k} q c
  have hs : (b.support : Set α) ⊆ Set.range e := fun i hi => ⟨⟨⟨i, hb i hi⟩⟩, rfl⟩
  refine ⟨Finsupp.comapDomain e b e.injective.injOn, ?_⟩
  exact (Finsupp.embDomain_comapDomain (f := e) hs).symm.trans (Finsupp.embDomain_eq_mapDomain e _)

theorem absentTransfer : AbsentTransferStatement.{v,p,r,g,d,w,m,n,k} := by
  intro F _ _ X _ _ M Q q c J B Y σ S empty two O grp fin order weights lift N
  let R : EllipticOrbits.{m,n} (↥(B.active S)) M.C M.Γ := absentOrbits O order
  refine ⟨two, B.active S, R, 0,
    fun e => awayLabels.{n,k} (q ∘ (B.M e.val).T.transfer.val) c, le_rfl, weights, ?_⟩
  intro l hl u v sep z hz e
  obtain ⟨y, matchAt, away⟩ := lift l hl e.val e.property
  obtain ⟨a, ha⟩ := awayRow.{n,k} (q ∘ (B.M e.val).T.transfer.val) c (Y e.val y) away
  refine ⟨y, fun _ => matchAt, fun h => (h e.property).elim, a, 0, 0, 0, ha, ?_⟩
  intro i
  exact isEmptyElim (show ULift.{n} Empty from i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
