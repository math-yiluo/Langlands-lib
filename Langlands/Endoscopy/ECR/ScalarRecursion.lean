import Langlands.Endoscopy.ECR.SupportedBranching
import Langlands.Endoscopy.Packet.DerivativeScalar

/-! # Induction on the order of a highest derivative -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Spectrum
open Packet
open scoped Classical
universe u v w i g r o
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

/-- A multiplicity-free nonempty target is detected on a test in the
prescribed component. Only the target packet needs a twist action here. -/
theorem exists_supported_ne_zero {Q : Parameter C} (M : S.PacketAt Q)
    (hm : M.MultiplicityFree) (j : M.Occ) (hi : LinearIndependent ℂ (S.theta Q.group))
    (ht : C.kind Q.group = .evenO → S.ComponentTests Q.group ∧
      ∃ t : S.DetTwist Q.group, Nonempty (t.PacketAction M)) (y : A Q.I) :
    ∃ f, S.Support Q y f ∧
      ∑ k, M.pairing k (Q.family.centralRelations.mkQ y) * S.theta Q.group (M.label k) f ≠ 0 := by
  by_contra! hz
  let b := Q.family.centralRelations.mkQ y
  apply M.packetVector_ne_zero hm b j
  apply S.realize_injective hi
  rw [map_zero]
  funext f
  change S.realize Q.group (∑ k, M.pairing k b • Finsupp.single (M.label k) 1) f = 0
  rw [← S.weightedValue_eq M (fun π => Finsupp.single π 1)]
  by_cases he : C.kind Q.group = .evenO
  · obtain ⟨tests, t, ⟨action⟩⟩ := ht he
    obtain ⟨f₁, f₂, h₁, h₂, ha⟩ := tests.split (Q.family.det y) f
    rw [S.weightedValue_add_test M _ _ ha, action.vanish t.commutes_single y h₂,
      add_zero, S.weightedValue_single]
    exact hz f₁ (S.support_of_component h₁)
  · rw [S.weightedValue_single]
    exact hz f (fun e => (he e).elim)

/-- A stable derivative as in Lemma C.3.1. `copies` lists the good occurrences
of the selected block before the endoscopic split. -/
structure ScalarDatum (S : Spectrum.{u,v,w,g,r} C) where
  P : Parameter.{u,v,w,i} C
  Q : Parameter.{u,v,w,i} C
  L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P
  M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q
  D : S.Irr P.group → S.Irr Q.group →₀ ℂ
  copies : Finset P.I
  ε : ℂ
  stable : L.StableDerivative M D ε
  simple : M.MultiplicityFree
  index : M.Occ
  zero : copies.card = 0 → ε = 1
  sign : copies.card = 1 → ε = 1 ∨ ε = -1

/-- A comparison at one pair of occurrence vectors, with the two scalars
of Proposition C.4.1. The orders count the two parts of the selected set. -/
structure SplitComparison (S : Spectrum.{u,v,w,g,r} C) {P Q : Parameter C}
    (L : S.PacketAt P) (M : S.PacketAt Q) (D : S.Irr P.group → S.Irr Q.group →₀ ℂ)
    (copies : Finset P.I) (x : A P.I) (y : A Q.I)
    (N T : ScalarDatum.{u,v,w,i,g,r,o} S) : Prop where
  negative : N.copies.card = (copies.filter fun j => x j ≠ 0).card
  positive : T.copies.card = (copies.filter fun j => x j = 0).card
  compare : ∀ f, S.Support Q y f → S.weightedValue L D (P.family.centralRelations.mkQ x) f =
    (N.ε * T.ε) * ∑ j, M.pairing j (Q.family.centralRelations.mkQ y) * S.theta Q.group (M.label j) f

namespace ScalarDatum
variable {A₀ : ScalarDatum.{u,v,w,i,g,r,o} S}

theorem one_of_small (hk : A₀.copies.card ≤ 1) : A₀.ε = 1 := by
  rcases Nat.eq_zero_or_pos A₀.copies.card with h | h
  · exact A₀.zero h
  · exact A₀.stable.one_of_sign A₀.simple A₀.index (A₀.sign (by omega))

/-- Data needed for orders greater than one. At one generator belonging to
the selected block there is a comparison with two cases in the family. -/
structure Recursion (Z : Set (ScalarDatum.{u,v,w,i,g,r,o} S)) : Prop where
  independent : ∀ a ∈ Z, 1 < a.copies.card → LinearIndependent ℂ (S.theta a.Q.group)
  twist : ∀ a ∈ Z, 1 < a.copies.card → C.kind a.Q.group = .evenO →
    S.ComponentTests a.Q.group ∧ ∃ t : S.DetTwist a.Q.group, Nonempty (t.PacketAction a.M)
  split : ∀ a ∈ Z, 1 < a.copies.card → ∃ j ∈ a.copies, ∃ y, ∃ n ∈ Z, ∃ t ∈ Z,
    S.SplitComparison a.L a.M a.D a.copies (e j) y n t

/-- Conditional scalar calculation of Corollary C.4.2. -/
theorem Recursion.one {Z : Set (ScalarDatum.{u,v,w,i,g,r,o} S)} (H : Recursion Z)
    (a : ScalarDatum S) (ha : a ∈ Z) : a.ε = 1 := by
  induction hk : a.copies.card using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases hs : a.copies.card ≤ 1
    · exact one_of_small hs
    have hl := lt_of_not_ge hs
    obtain ⟨j, hj, y, n, hn, t, ht, hc⟩ := H.split a ha hl
    have hneg : n.copies.card = 1 := by
      rw [hc.negative]
      have eq : (a.copies.filter fun m => e j m ≠ 0) = {j} := by
        ext m
        by_cases hm : m = j <;> simp [e, hm, hj]
      rw [eq, Finset.card_singleton]
    have hpos : t.copies.card = a.copies.card - 1 := by
      rw [hc.positive]
      have eq : (a.copies.filter fun m => e j m = 0) = a.copies.erase j := by
        ext m
        by_cases hm : m = j <;> simp [e, hm, and_comm]
      rw [eq, Finset.card_erase_of_mem hj]
    have en := n.one_of_small hneg.le
    have et := ih _ (show t.copies.card < k by omega) t ht rfl
    obtain ⟨f, hf, hne⟩ := exists_supported_ne_zero a.M a.simple a.index
      (H.independent a ha hl) (H.twist a ha hl) y
    apply (a.stable.scalar a.simple a.index).resolve_left
    intro hz
    have h := hc.compare f hf
    rw [en, et, one_mul, one_mul] at h
    apply hne
    rw [← h]
    simp [weightedValue, a.stable.vanish hz]

end ScalarDatum

variable {P Q : Parameter C} {L : S.PacketAt P} {M : S.PacketAt Q}
    {D : S.Irr P.group → S.Irr Q.group →₀ ℂ} {U : A P.I → A Q.I} {copies : Finset P.I}

theorem ScalarDatum.Recursion.supported {Z : Set (ScalarDatum.{u,v,w,i,g,r,o} S)}
    (H : ScalarDatum.Recursion Z)
    (hc : ∀ x, ∃ n ∈ Z, ∃ t ∈ Z, S.SplitComparison L M D copies x (U x) n t) :
    S.SupportedIdentity L M U D := by
  intro x f hf
  obtain ⟨n, hn, t, ht, h⟩ := hc x
  rw [h.compare f hf, H.one n hn, H.one t ht, one_mul, one_mul]

/-- At multiplicity at most one the two factors need only the base cases. -/
theorem supported_of_small (hk : copies.card ≤ 1)
    (hc : ∀ x, ∃ n t : ScalarDatum.{u,v,w,i,g,r,o} S,
      S.SplitComparison L M D copies x (U x) n t) : S.SupportedIdentity L M U D := by
  intro x f hf
  obtain ⟨n, t, h⟩ := hc x
  have hn : n.copies.card ≤ 1 := by
    rw [h.negative]
    exact (Finset.card_filter_le _ _).trans hk
  have ht : t.copies.card ≤ 1 := by
    rw [h.positive]
    exact (Finset.card_filter_le _ _).trans hk
  rw [h.compare f hf, n.one_of_small hn, t.one_of_small ht, one_mul, one_mul]

end Langlands.Endoscopy.ECR.Spectrum
