import Langlands.Endoscopy.Classification.LocalIndexTwoAubert
import Langlands.Endoscopy.CoTempered.ComponentSingle

/-! # Character terms of the index-two extension system under reindexing -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open BaseChange MeasureTheory HarmonicAnalysis

universe g r i j

section Roots
variable {ι : Type i} {κ : Type j} (a : Equiv.Perm ι) (b : Equiv.Perm κ)
  (e : κ ↪ ι)

theorem map_action (he : ∀ k, e (b k) = a (e k)) (s : Finset κ) :
    (s.map b.toEmbedding).map e = (s.map e).map a.toEmbedding := by
  rw [Finset.map_map, Finset.map_map]
  exact congrArg (fun f => s.map f) (Function.Embedding.ext he)

variable [LinearOrder ι] [LinearOrder κ]

private theorem twice_count (ha : Function.Involutive a) (s : Finset ι)
    (hs : s.map a.toEmbedding = s) :
    orbitCount a s + orbitCount a s = s.card + (s.filter fun x => x = a x).card := by
  let p := s.filter fun x => x ≤ a x
  let q := s.filter fun x => a x ≤ x
  have hm : q = p.map a.toEmbedding := by
    calc
      q = (s.map a.toEmbedding).filter (fun x => a x ≤ x) := by rw [hs]
      _ = p.map a.toEmbedding := by
        rw [Finset.filter_map]
        simp only [p, Function.comp_apply, Equiv.coe_toEmbedding, show ∀ x, a (a x) = x from ha]
  have hu : p ∪ q = s := by
    ext x
    simp only [p, q, Finset.mem_union, Finset.mem_filter, ← and_or_left, le_total, and_true]
  have hi : p ∩ q = s.filter (fun x => x = a x) := by
    ext x
    simp only [p, q, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩
  have hc := Finset.card_union_add_card_inter p q
  rw [hu, hi, hm, Finset.card_map] at hc
  exact hc.symm

/-- A stable face has the same orbit count in any equivariant embedding,
even when the embedding changes the order of the simple roots. -/
theorem orbitCount_map (ha : Function.Involutive a) (hb : Function.Involutive b)
    (he : ∀ k, e (b k) = a (e k)) (s : Finset κ) (hs : s.map b.toEmbedding = s) :
    orbitCount a (s.map e) = orbitCount b s := by
  have h := twice_count a ha (s.map e) (by rw [← map_action a b e he, hs])
  rw [Finset.filter_map, Finset.card_map, Finset.card_map] at h
  simp only [Function.comp_apply, ← he, e.injective.eq_iff] at h
  have h' := twice_count b hb s hs
  omega
end Roots

attribute [local instance] LocalGroup.identity_locallyCompactSpace
  LocalGroup.identityHaar_isHaarMeasure

variable {L : LocalGroup.{g}} [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ] (e : κ ≃ ι)

private def perm : Equiv.Perm κ := (e.trans C.action.a).trans e.symm

omit [Fintype κ] [LinearOrder κ] [Fintype ι] in
private theorem perm_apply (k : κ) : e.toEmbedding (perm C e k) = C.action.a (e.toEmbedding k) :=
  e.apply_symm_apply _

/-- Pull a terminal family and its component action back to a small finite
index type for the local packet model. -/
def extensionData : L.ExtensionData κ where
  D := D
  P s := C.P (s.map e.toEmbedding)
  M s := C.M (s.map e.toEmbedding)
  U s := C.U (s.map e.toEmbedding)
  h _ := C.dec _
  closed _ := C.closed _
  unimodular _ := C.unimod _
  hP _ _ h := C.anti (Finset.map_subset_map.mpr h)
  hU _ _ h := C.mono (Finset.map_subset_map.mpr h)
  F := {
    θ := C.action.θ
    a := perm C e
    parabolic s g := by
      rw [map_action _ _ _ (perm_apply C e)]
      exact C.action.parabolic _ g
    levi s g := by
      rw [map_action _ _ _ (perm_apply C e)]
      exact C.action.levi _ g
    radical s g := by
      rw [map_action _ _ _ (perm_apply C e)]
      exact C.action.radical _ g }
  hF := C.conj
  ha k := by
    apply e.toEmbedding.injective
    change e.toEmbedding (perm C e (perm C e k)) = _
    rw [perm_apply, perm_apply, C.square]
  z := Z.total
  zε := Z.fixed

variable (I : L.ExtensionSystem.{g,r} κ (extensionData C Z e)) (π : L.Irr.{g,max g r})
  {m : ℕ} (E : ExactTerminal C (L.model π) m)

/-- The ordinary alternating sum in the extension system uses all faces. -/
theorem extension_inner : InnerTerms C I.models π m Z L.identityHaar E := by
  intro f _
  change I.inner π f = _
  rw [I.inner_apply, Finset.mul_sum]
  refine Fintype.sum_equiv e.finsetCongr _ _ fun s => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map, pow_add, mul_assoc]
  rfl

/-- The outer alternating sum retains exactly the stable faces and
uses the natural transport on their normalized induction terms. -/
theorem extension_stable : StableTerms C I.models π m Z L.identityHaar E := by
  refine ⟨rfl, fun f _ => ?_⟩
  change I.outer π f = _
  rw [I.outer_apply, Finset.mul_sum]
  let S := extensionData C Z e
  have he : ∀ k, e.toEmbedding (S.F.a k) = C.action.a (e.toEmbedding k) := perm_apply C e
  have stable (s : Finset κ) : (s.map e.toEmbedding).map C.action.a.toEmbedding =
      s.map e.toEmbedding ↔ s.map S.F.a.toEmbedding = s := by
    rw [← map_action _ _ _ he, (Finset.map_injective e.toEmbedding).eq_iff]
  refine Finset.sum_bij (fun s _ => s.map e.toEmbedding) ?_ ?_ ?_ ?_
  · exact fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (stable s).mpr (Finset.mem_filter.mp hs).2⟩
  · exact fun _ _ _ _ h => Finset.map_injective e.toEmbedding h
  · intro t ht
    obtain ⟨s, rfl⟩ := e.finsetCongr.surjective t
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (stable s).mp (Finset.mem_filter.mp ht).2⟩, rfl⟩
  · intro s hs
    have h : s.map S.F.a.toEmbedding = s := (Finset.mem_filter.mp hs).2
    rw [orbitCount_map _ _ _ C.square S.ha he s h, pow_add, mul_assoc]
    unfold term naturalTrace
    rw [dite_eq_left h, dite_eq_left ((stable s).mpr h)]
    rfl

/-- Identification of the packet label from the reindexed extension system
once the support degree and exactness in the terminal family are known. -/
theorem extension_label (degree : I.deg π = m) (exactness : ExactTerminal C (L.model π) m) :
    LabelTerms C I.models π m Z L.identityHaar := by
  refine ⟨exactness, ?_, extension_inner C Z e I π exactness,
    extension_stable C Z e I π exactness, I.computes π⟩
  change Z.total + I.deg π = _
  rw [degree, Nat.add_comm]

end Langlands.Endoscopy.CoTempered.ComponentEuler
