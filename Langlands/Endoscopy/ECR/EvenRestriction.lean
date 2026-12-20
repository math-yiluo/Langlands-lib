import Langlands.Endoscopy.ECR.UnitaryLine

/-! # The tempered tail at even multiplicity -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open CoTempered Finsupp Multiset
open scoped Classical
variable {W U : Type*} {S : DerivativeSystem W} {j : S.Rep ↪ U}
    {F A : Module.End ℕ (U →₀ ℕ)} {σ r s : S.Rep} {extra : Multiset (W × ℕ)}

/-- The values at all block generators separate the members of this packet. -/
def SeparatesAt (S : DerivativeSystem W) (φ : Multiset (W × ℕ)) : Prop :=
  ∀ a b, S.param a = φ → S.param b = φ →
    (∀ x d, (x,d) ∈ φ → S.gen a x d = S.gen b x d) → a = b

theorem PairRestriction.member (H : PairRestriction S j r A extra)
    (h : Finsupp.single (j σ) 1 ≤ A (Finsupp.single (j r) 1)) :
    S.param σ = S.param r + extra ∧ ∀ c e, (c,e) ∈ S.param r → S.gen σ c e = S.gen r c e := by
  obtain ⟨t,ht,hp,hg⟩ := H (j σ) (Nat.ne_of_gt (single_le_iff.mp h))
  exact j.injective ht ▸ And.intro hp hg

/-- An induction introducing no new generators has only one constituent
when its multiplicities are at most one and the old pairing determines the label. -/
theorem PairRestriction.irreducible (H : PairRestriction S j r A extra)
    (ho : extra ⊆ S.param r) (hs : SeparatesAt S (S.param r + extra))
    (hm : ∀ u, A (Finsupp.single (j r) 1) u ≤ 1) (hn : A (Finsupp.single (j r) 1) ≠ 0) :
    ∃ t, A (Finsupp.single (j r) 1) = Finsupp.single (j t) 1 ∧ S.param t = S.param r + extra ∧
      ∀ c e, (c,e) ∈ S.param t → S.gen t c e = S.gen r c e := by
  obtain ⟨u,hu⟩ : ∃ u, A (Finsupp.single (j r) 1) u ≠ 0 := by
    by_contra! h
    exact hn (Finsupp.ext h)
  obtain ⟨t,rfl,hp,hg⟩ := H u hu
  have hold (c e) (h : (c,e) ∈ S.param r + extra) : (c,e) ∈ S.param r :=
    (mem_add.mp h).elim id (fun he => ho he)
  refine ⟨t,?_,hp,fun c e h => hg c e (hold c e (hp ▸ h))⟩
  ext v
  by_cases h : v = j t
  · subst v
    rw [single_eq_same]
    exact le_antisymm (hm _) (Nat.one_le_iff_ne_zero.mpr hu)
  · rw [single_eq_of_ne h]
    by_contra hv
    obtain ⟨a,ha,he,hg'⟩ := H v hv
    have hat := hs a t he hp fun c e hh =>
      (hg' c e (hold c e hh)).trans (hg c e (hold c e hh)).symm
    exact h (ha.symm.trans (congrArg j hat))

/-- The repeated induction clause on a unitary line follows from packet
separation, multiplicity one and restriction on the old generators. -/
theorem PairRestriction.repeated (H : PairRestriction S j r A extra)
    (hs : SeparatesAt S (S.param r + extra)) (hm : ∀ u, A (Finsupp.single (j r) 1) u ≤ 1)
    (ho : extra ≤ S.param r) (h : Finsupp.single (j σ) 1 ≤ A (Finsupp.single (j r) 1)) :
    A (Finsupp.single (j r) 1) = Finsupp.single (j σ) 1 := by
  have hn : A (Finsupp.single (j r) 1) (j σ) ≠ 0 := Nat.ne_of_gt (single_le_iff.mp h)
  obtain ⟨t,he,_⟩ := H.irreducible (subset_of_le ho) hs hm (by intro hz; simp [hz] at hn)
  by_cases ht : j σ = j t
  · rw [he,ht]
  · simp [he,single_eq_of_ne ht] at hn

theorem UnitaryLine.of_restriction {c : ℕ} (h : UnitaryDerivative F A c) (hc : 0 < c)
    (hz : ∀ t, ¬extra ≤ S.param t → F (single (j t) 1) = 0)
    (hr : ∀ t, extra ≤ S.param t → ∃ a, single (j t) 1 ≤ A (single (j a) 1) ∧
      single (j a) 1 ≤ F (single (j t) 1))
    (hp : ∀ t, PairRestriction S j t A extra)
    (hs : ∀ t, SeparatesAt S (S.param t + extra))
    (hm : ∀ t u, A (single (j t) 1) u ≤ 1) : UnitaryLine S j F A extra c := by
  refine ⟨h,hc,hz,?_,fun t _ => (hp t).repeated (hs t) (hm t)⟩
  intro t ht
  obtain ⟨a,ha,hf⟩ := hr t ht
  exact ⟨a,ha,hf,hp a⟩

variable {k d : ℕ} {b : W} {D : PreviousDerivative F (j σ) k}

/-- When `k` is the even multiplicity, `s` has two copies left and `r` has none. `A` adds a pair of full
segments and `B` adds their shortened counterparts. -/
structure EvenRestriction (S : DerivativeSystem W) (j : S.Rep ↪ U) {σ : S.Rep}
    (D : PreviousDerivative F (j σ) k) (s r : S.Rep) (b : W) (d : ℕ) : Prop where
  baseLabel : D.r = j s
  occurs : single (j s) 1 ≤ D.A (single (j r) 1)
  base : PairRestriction S j r D.A (replicate 2 (b,d))
  full : PairRestriction S j s (D.A ^ D.l) (replicate (2*D.l) (b,d))
  shortened : PairRestriction S j r (D.B ^ D.l)
    (if 2 < d then replicate (k-2) (b,d-2) else 0)
  simple : ∀ u, (D.B ^ D.l) (single (j r) 1) u ≤ 1
  separates : SeparatesAt S (S.param r + if 2 < d then replicate (k-2) (b,d-2) else 0)

namespace EvenRestriction
variable (H : EvenRestriction S j D s r b d)
include H

theorem original (hk : Even k) :
    S.param σ = S.param r + replicate k (b,d) ∧
    ∀ c e, (c,e) ∈ S.param r → S.gen σ c e = S.gen r c e := by
  obtain ⟨hp,hg⟩ := H.base.member H.occurs
  obtain ⟨hp',hg'⟩ := H.full.single (σ := σ) (by rw [← H.baseLabel,D.induced])
  have he : k = 2 + 2 * D.l := by
    have h := D.size
    obtain ⟨m,hm⟩ := hk
    rcases D.base with hn | ⟨hn,_⟩ <;> omega
  constructor
  · rw [hp',hp,add_assoc,← replicate_add,← he]
  · exact fun c e h => (hg' c e (by rw [hp]; exact subset_add_left h)).trans (hg c e h)

/-- Vanishing at full order forces the shortened block to be old, unless
its length is zero. Thus restriction determines the entire new character. -/
theorem tail [DecidableEq W] (hk : Even k) (hd : 2 ≤ d) (hc : S.Criterion)
    (hz : S.deriv b d σ = none) :
    ∃ τ, (D.B ^ D.l) (single (j r) 1) = single (j τ) 1 ∧
      S.param τ = S.param σ - replicate k (b,d) +
        (if 2 < d then replicate (k-2) (b,d-2) else 0) ∧
      ∀ c e, (c,e) ∈ S.param τ → S.gen τ c e = S.gen σ c e := by
  obtain ⟨hp,hg⟩ := H.original hk
  let extra := if 2 < d then replicate (k-2) (b,d-2) else 0
  have ho : extra ⊆ S.param r := by
    intro x hx
    dsimp [extra] at hx
    split_ifs at hx with h
    · have hm : (b,d) ∈ S.param σ := by
        rw [hp]
        exact subset_add_right (mem_replicate.mpr ⟨by have := D.size; omega,rfl⟩)
      have hm' := ((hc.deriv_eq_none_iff σ b d hd hm).mp hz).resolve_right (by omega)
      have hb := hm'.2.1
      rw [hp,mem_add] at hb
      rw [eq_of_mem_replicate hx]
      exact hb.resolve_right (by simp [mem_replicate]; omega)
    · simp at hx
  have hn : ∀ n : ℕ, (D.B ^ n) (single (j r) 1) ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact fun h => ih (D.faithful _ h)
  obtain ⟨τ,he,hp',hg'⟩ := H.shortened.irreducible ho H.separates H.simple (hn _)
  refine ⟨τ,he,by rw [hp,add_tsub_cancel_right]; exact hp',?_⟩
  intro c e h
  have ho' : (c,e) ∈ S.param r := (mem_add.mp (hp' ▸ h)).elim id (fun ha => ho ha)
  exact (hg' c e h).trans (hg c e ho').symm

end EvenRestriction
end Langlands.Endoscopy.ECR
