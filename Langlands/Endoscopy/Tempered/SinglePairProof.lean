import Langlands.Endoscopy.Tempered.SinglePairStatement
import Langlands.Endoscopy.Tempered.PacketReturnProof
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Passing from a single inserted good pair to all representatives -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {q : B.Presentation x}

/-- Fill the residual slots directly and use one flip per good pair. -/
theorem ZeroOnSecond.word {s : A (B.P x).I} (hs : ZeroOnSecond q s) :
    ∃ u : q.Word, u.perm = 1 ∧ q.component u = s := by
  let flip : Fin q.t → ZMod 2 := fun j =>
    if h : B.C.goodType (B.P x).group (q.gl j) then
      s (q.places (.inr (⟨j, h⟩, false))) else 0
  let u : q.Word :=
    { flip := flip
      perm := 1
      preserves := fun _ => rfl
      s₀ := fun j => s (q.places (.inl j)) }
  refine ⟨u, rfl, ?_⟩
  funext k
  obtain ⟨j, rfl⟩ := q.places.surjective k
  have hk : ∀ i, q.keep i = q.places (.inl i) := fun _ => rfl
  rcases j with j | ⟨j, _ | _⟩
  · simp [PacketTable.Presentation.component, BlockProjection.pad, Finset.sum_apply,
      hk, e, q.places.injective.eq_iff, u]
  · have hf (k : {j // B.C.goodType (B.P x).group (q.gl j)}) :
        u.flip k.val = s (q.places (.inr (k, false))) := dite_eq_left k.property
    simp [PacketTable.Presentation.component, BlockProjection.pad, Finset.sum_apply,
      hk, e, q.places.injective.eq_iff, hf]
  · simp [PacketTable.Presentation.component, BlockProjection.pad, Finset.sum_apply,
      hk, e, q.places.injective.eq_iff, hs j]

theorem second_or_central (q : B.Presentation x)
    (h : Subsingleton {j // B.C.goodType (B.P x).group (q.gl j)}) (s : A (B.P x).I) :
    ZeroOnSecond q s ∨ ZeroOnSecond q (s + z _) := by
  by_cases h0 : ZeroOnSecond q s
  · exact .inl h0
  right
  obtain ⟨j, hj⟩ := not_forall.mp h0
  intro k
  rw [h.elim k j, Pi.add_apply]
  have h1 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  rw [h1 _ hj]
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

theorem free_of_disjoint {N : q.Counts} (hm : (B.packet q.residual).MultiplicityFree)
    (hf : N.MultiplicityFree) (hd : N.Disjoint) : (B.packet x).MultiplicityFree := by
  intro j k eq
  obtain ⟨⟨a, b⟩, rfl⟩ := N.matchOcc.surjective j
  obtain ⟨⟨c, d⟩, rfl⟩ := N.matchOcc.surjective k
  rw [N.preserves, N.preserves] at eq
  have hac : a = c := by
    apply hm
    exact of_not_not fun h => hd _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ h b d eq
  subst c
  have hbd : b = d := hf _ ⟨a, rfl⟩ eq
  subst d
  rfl

variable {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators}

theorem Assigned.eq {N : q.Counts} (ha : Assigned R q N)
    (hm : (B.packet x).MultiplicityFree) {ℓ} (hl : Labels R q N ℓ) :
    ℓ = (B.packet x).pairing := by
  obtain ⟨f, hlabel, hpair⟩ := ha ℓ hl
  funext j
  ext b
  have e : f j = j := hm (hlabel j)
  exact (hpair j b).symm.trans (congrArg (fun t => (B.packet x).pairing t b) e)

private theorem central {s : A (B.P x).I}
    (hd : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0)
    (hc : CentralMatches D q) (hs : ¬ZeroOnSecond q s)
    (h : ECR.ECR2Statement (B.packet x) (D.E x (s + z _))) :
    ECR.ECR2Statement (B.packet x) (D.E x s) := by
  intro f hf t ht
  obtain ⟨k, hk, he⟩ := hc s hs f hf t ht
  have hf' : B.S.Support (B.P x) (s + z _) f := by
    intro hkind
    simpa only [GoodFamily.plus, LinearMap.mem_ker, map_add, hd hkind, add_zero]
      using hf hkind
  rw [← he, h f hf' k hk]
  simp only [ECR.Spectrum.distribution, map_add, GoodFamily.central_zero, add_zero]

end InducedLabels

open InducedLabels

set_option maxHeartbeats 1500000 in
theorem singlePair : SinglePairStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x q A hp ht _hq hsingle hm hd ha hdet hc hs
  have hf := free_of_disjoint (q := q) hm (A.free q) hd
  obtain ⟨ℓ, ⟨hl, _, _, hreturn⟩, _⟩ := packetReturn R q A
  obtain ⟨hreal, hcomp, hvalue, _⟩ := hreturn (ha.eq hf hl)
  have hecr (s : Packet.A (B.P x).I) (h : ZeroOnSecond q s) :
      ECR.ECR2Statement (B.packet x) (D.E x s) := by
    obtain ⟨u, hu, he⟩ := h.word
    have e : q.component u + (B.P x).sArthur = s := by
      rw [PacketTable.sArthur_eq_zero hp ht, add_zero, he]
    rw [← e]
    intro f hsup t hmatch
    exact (hs u hu f hsup t hmatch).trans (hvalue q u f).symm
  have hall : D.ECR2 x := by
    intro s
    by_cases h : ZeroOnSecond q s
    · exact hecr _ h
    exact central hdet hc h (hecr _ ((second_or_central q hsingle s).resolve_left h))
  refine ⟨⟨hp, fun j s => GoodFamily.addChar_sign _ _⟩, hf, (hreal q).1, hall, hcomp, ?_⟩
  intro p u f s
  exact ⟨hvalue p u f, fun h t ht => (hall s f h t ht).trans (hvalue p u f)⟩

end Langlands.Endoscopy.Tempered
