import Langlands.Covering.KazhdanPatterson.KPTraceRealSpectrum

/-! # Replacing a nonreal pair by two positive roots -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Polynomial
open scoped Classical ComplexConjugate
variable {m : ℕ}

/-- Replace the entries at two indices while retaining the original ordering. -/
def kpTraceReplacePair (z : Fin m → ℂ) (i j : Fin m) (a b : ℝ) (k : Fin m) : ℂ :=
  if k = i then a else if k = j then b else z k

/-- Number of nonreal entries in an ordered list of complex roots. -/
def kpTraceNonrealCount (z : Fin m → ℂ) : ℕ :=
  (Finset.univ.filter (fun i => (z i).im ≠ 0)).card

namespace RealSpinSpectrum
variable {x : GeneralLinear m ℝ} {z : Fin m → ℂ} {i j : Fin m} {a b : ℝ}

private theorem pair_comm (u v : ℂ) : kpTraceRealPairSign u v = kpTraceRealPairSign v u := by
  have hc : conj u = v ↔ conj v = u := by
    constructor <;> rintro rfl <;> simp
  by_cases h : conj u = v
  · subst v
    simp [kpTraceRealPairSign]
  simp only [kpTraceRealPairSign, ite_eq_right h, ite_eq_right (mt hc.mpr h)]
  simp only [show (u.im = 0 ∧ v.im = 0 ∧ u.re < 0 ∧ v.re < 0) ↔
    (v.im = 0 ∧ u.im = 0 ∧ v.re < 0 ∧ u.re < 0) by tauto]

private theorem pair_pos (ha : 0 < a) (w : ℂ) : kpTraceRealPairSign a w = 1 := by
  simp [kpTraceRealPairSign, kpTraceRealSign, ha.not_gt]

theorem sign_replace (h : RealSpinSpectrum x z) (hij : i < j) (hj : z j = conj (z i))
    (hi : (z i).im ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    kpTraceRealRootSign z = kpTraceRealRootSign (kpTraceReplacePair z i j a b) *
      kpTraceRealSign (z i).re := by
  let w := kpTraceReplacePair z i j a b
  have lone (k l : Fin m) (hk : k = i ∨ k = j) (h₁ : k = i → l ≠ j) (h₂ : k = j → l ≠ i) :
      kpTraceRealPairSign (z k) (z l) = kpTraceRealPairSign (w k) (w l) := by
    rcases hk with e | e <;> subst k
    · have hc : conj (z i) ≠ z l := by
        rw [← hj]
        exact h.injective.ne (h₁ rfl).symm
      rw [show w i = (a : ℂ) by simp [w, kpTraceReplacePair], pair_pos ha]
      simp [kpTraceRealPairSign, hc, hi]
    · have hc : conj (z j) ≠ z l := by
        rw [hj, starRingEnd_self_apply]
        exact h.injective.ne (h₂ rfl).symm
      have hn : (z j).im ≠ 0 := by simp [hj, hi]
      rw [show w j = (b : ℂ) by simp [w, kpTraceReplacePair, hij.ne'], pair_pos hb]
      simp [kpTraceRealPairSign, hc, hn]
  let p : KPIndexPair m := ⟨(i,j),hij⟩
  let F := fun (t : Fin m → ℂ) (q : KPIndexPair m) => kpTraceRealPairSign (t q.1.1) (t q.1.2)
  have he : (∏ q ∈ Finset.univ.erase p, F z q) = ∏ q ∈ Finset.univ.erase p, F w q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hn := (Finset.mem_erase.mp hq).1
    obtain ⟨⟨k,l⟩,hkl⟩ := q
    change k < l at hkl
    have hd (hk : k = i) (hl : l = j) : False := hn (Subtype.ext (Prod.ext hk hl))
    have hr (hk : k = j) (hl : l = i) : False := by omega
    change kpTraceRealPairSign (z k) (z l) = kpTraceRealPairSign (w k) (w l)
    by_cases hk : k = i ∨ k = j
    · exact lone k l hk hd hr
    by_cases hl : l = i ∨ l = j
    · rw [pair_comm (z k), pair_comm (w k)]
      exact lone l k hl (fun e f => hr f e) (fun e f => hd f e)
    push Not at hk hl
    simp [w, kpTraceReplacePair, hk.1, hk.2, hl.1, hl.2]
  have hz : F z p = kpTraceRealSign (z i).re := by
    change kpTraceRealPairSign (z i) (z j) = _
    simp [kpTraceRealPairSign, hj]
  have hw : F w p = 1 := by
    change kpTraceRealPairSign (w i) (w j) = 1
    rw [show w i = (a : ℂ) by simp [w, kpTraceReplacePair], pair_pos ha]
  change (∏ q, F z q) = (∏ q, F w q) * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
    ← Finset.prod_erase_mul _ (F w) (Finset.mem_univ p), he, hz, hw, mul_one]

theorem count_replace (z : Fin m → ℂ) (i j : Fin m) (hi : (z i).im ≠ 0) (a b : ℝ) :
    kpTraceNonrealCount (kpTraceReplacePair z i j a b) < kpTraceNonrealCount z := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases h : k = i
    · simp [kpTraceReplacePair,h] at hk
    by_cases h' : k = j
    · rw [kpTraceReplacePair, ite_eq_right h, ite_eq_left h', Complex.ofReal_im] at hk
      exact (hk rfl).elim
    simpa only [kpTraceReplacePair, ite_eq_right h, ite_eq_right h'] using hk
  · intro h
    have he := h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
    apply (Finset.mem_filter.mp he).2
    simp [kpTraceReplacePair]

theorem prod_erase_pair (z : Fin m → ℂ) (hij : i < j) :
    (∏ k, (X - C (z k))) = (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (z k))) *
      ((X - C (z i)) * (X - C (z j))) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ hj,
    mul_assoc, mul_comm (X - C (z j))]

theorem prod_replace (z : Fin m → ℂ) (hij : i < j) (a b : ℝ) :
    (∏ k, (X - C (kpTraceReplacePair z i j a b k))) =
      (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (z k))) *
        ((X - C (a : ℂ)) * (X - C (b : ℂ))) := by
  rw [prod_erase_pair _ hij]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    simp [kpTraceReplacePair,hk.1,hk.2.1]
  · simp [kpTraceReplacePair,hij.ne']

private theorem sq_avoid (ha : 0 < a)
    (ha' : a ∉ Finset.univ.image (fun k => Real.sqrt ((z k ^ 2).re))) (l : Fin m) :
    (a : ℂ) ^ 2 ≠ z l ^ 2 := by
  intro e
  apply ha'
  refine Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩
  rw [← e, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq ha.le]

theorem exists_exclusions (h : RealSpinSpectrum x z) (i j : Fin m) :
    ∃ S : Finset ℝ, ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → a ∉ S → b ∉ S →
      (∀ k, kpTraceReplacePair z i j a b k ≠ 0) ∧
      Function.Injective ((kpTraceReplacePair z i j a b) ^ 2) := by
  refine ⟨Finset.univ.image (fun k => Real.sqrt ((z k ^ 2).re)), ?_⟩
  intro a b ha hb hab ha' hb'
  have hab' : (a : ℂ) ^ 2 ≠ (b : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ne_eq, Complex.ofReal_inj]
    exact fun e => hab ((sq_eq_sq₀ ha.le hb.le).mp e)
  have h₁ := sq_avoid ha ha'
  have h₂ := sq_avoid hb hb'
  constructor
  · intro k
    unfold kpTraceReplacePair
    split_ifs <;> simp [ha.ne',hb.ne',h.2.1]
  intro k l e
  simp only [Pi.pow_apply, kpTraceReplacePair] at e
  split_ifs at e <;> first
    | solve | subst_vars; rfl
    | exact False.elim (hab' e)
    | exact False.elim (hab' e.symm)
    | exact False.elim (h₁ _ e)
    | exact False.elim (h₂ _ e)
    | exact False.elim (h₁ _ e.symm)
    | exact False.elim (h₂ _ e.symm)
    | exact h.2.2 e

end RealSpinSpectrum
end Langlands.KazhdanPatterson
