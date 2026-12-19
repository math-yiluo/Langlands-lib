import Langlands.Covering.KazhdanPatterson.KPTraceRealStarSign

/-! # Cancellation of signs in conjugation-stable root systems -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open scoped Classical ComplexConjugate
open Finset

theorem kpTraceRealSign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    kpTraceRealSign (a * b) = kpTraceRealSign a * kpTraceRealSign b := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · simp [kpTraceRealSign, ha, hb, (mul_pos_of_neg_of_neg ha hb).not_gt]
  · simp [kpTraceRealSign, ha, hb.not_gt, mul_neg_of_neg_of_pos ha hb]
  · simp [kpTraceRealSign, ha.not_gt, hb, mul_neg_of_pos_of_neg ha hb]
  · simp [kpTraceRealSign, ha.not_gt, hb.not_gt, (mul_pos ha hb).not_gt]

private theorem sign_prod_aux {ι : Type} [DecidableEq ι] (c : ι → ι) (hc : Function.Involutive c)
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (hconj : ∀ i, z (c i) = conj (z i))
    (s : Finset ι) (hs : ∀ i ∈ s, c i ∈ s) :
    (∏ i ∈ s, z i).re ≠ 0 ∧ kpTraceRealSign (∏ i ∈ s, z i).re =
      ∏ i ∈ s, if c i = i then kpTraceRealSign (z i).re else 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h, kpTraceRealSign]
    rw [← mul_prod_erase _ z hi, ← mul_prod_erase _ (fun j =>
      if c j = j then kpTraceRealSign (z j).re else 1) hi]
    by_cases h : c i = i
    · have e : conj (z i) = z i := (hconj i).symm.trans (congrArg z h)
      have hn : (z i).re ≠ 0 := fun he =>
        hz i (by rw [← Complex.conj_eq_iff_re.mp e, he, Complex.ofReal_zero])
      obtain ⟨hne, hp⟩ := ih _ (erase_ssubset hi) (by
        intro j hj
        obtain ⟨hj, hj'⟩ := mem_erase.mp hj
        exact mem_erase.mpr ⟨fun he => hj (hc.injective (he.trans h.symm)), hs _ hj'⟩)
      rw [Complex.mul_re, Complex.conj_eq_iff_im.mp e, zero_mul, sub_zero,
        ite_eq_left h, kpTraceRealSign_mul hn hne, hp]
      exact ⟨mul_ne_zero hn hne, rfl⟩
    · have hi' : c i ∈ s.erase i := mem_erase.mpr ⟨h, hs i hi⟩
      have hf : c (c i) ≠ c i := fun e => h (hc.injective e)
      obtain ⟨hne, hp⟩ := ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset (c i) _)
        (erase_ssubset hi)) (by
          intro j hj
          obtain ⟨hj, hj'⟩ := mem_erase.mp hj
          obtain ⟨hj', hj''⟩ := mem_erase.mp hj'
          exact mem_erase.mpr ⟨fun he => hj' (hc.injective he), mem_erase.mpr
            ⟨fun he => hj (hc.injective (he.trans (hc i).symm)), hs _ hj''⟩⟩)
      have hn := Complex.normSq_pos.mpr (hz i)
      rw [← mul_prod_erase _ z hi', ← mul_prod_erase _ (fun j =>
        if c j = j then kpTraceRealSign (z j).re else 1) hi',
        ← mul_assoc, hconj, Complex.mul_conj, Complex.re_ofReal_mul,
        ite_eq_right h, ite_eq_right hf, one_mul, one_mul, kpTraceRealSign_mul hn.ne' hne, hp]
      exact ⟨mul_ne_zero hn.ne' hne, by simp [kpTraceRealSign, hn.not_gt]⟩

/-- Only the fixed indices of the conjugation involution contribute to the sign. -/
theorem kpTraceRealSign_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ι) (hc : Function.Involutive c)
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (hconj : ∀ i, z (c i) = conj (z i)) :
    kpTraceRealSign (∏ i, z i).re =
      ∏ i, if c i = i then kpTraceRealSign (z i).re else 1 :=
  (sign_prod_aux c hc z hz hconj univ (fun _ _ => mem_univ _)).2

variable {r : ℕ}

/-- Apply an injection to the two indices and put them back in increasing order. -/
def KPIndexPair.mapInj (c : Fin r → Fin r) (hc : Function.Injective c)
    (p : KPIndexPair r) : KPIndexPair r :=
  if h : c p.val.1 < c p.val.2 then ⟨(c p.val.1, c p.val.2), h⟩
  else ⟨(c p.val.2, c p.val.1), (lt_or_gt_of_ne (hc.ne p.property.ne)).resolve_left h⟩

theorem KPIndexPair.mapInj_involutive {c : Fin r → Fin r} (hc : Function.Involutive c) :
    Function.Involutive (KPIndexPair.mapInj c hc.injective) := by
  rintro ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  by_cases h : c i < c j <;>
    simp [KPIndexPair.mapInj, h, hc i, hc j, hij, hij.asymm]

theorem KPIndexPair.mapInj_fixed_iff {c : Fin r → Fin r} (hc : Function.Involutive c)
    (p : KPIndexPair r) :
    KPIndexPair.mapInj c hc.injective p = p ↔
      (c p.val.1 = p.val.1 ∧ c p.val.2 = p.val.2) ∨ c p.val.1 = p.val.2 := by
  rcases p with ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  simp only [mapInj]
  split
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    have e : c i = j → c j = i := fun he => he ▸ hc i
    grind
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    have e : c i = j → c j = i := fun he => he ▸ hc i
    grind

private theorem prod_off_diag (f : Fin r → Fin r → ℤˣ) :
    (∏ i, ∏ j, if i = j then 1 else f i j) =
      ∏ p : KPIndexPair r, f p.val.1 p.val.2 * f p.val.2 p.val.1 := by
  have hswap :
      (∏ p : Fin r × Fin r, if p.2 < p.1 then f p.1 p.2 else 1) =
        ∏ p : Fin r × Fin r, if p.1 < p.2 then f p.2 p.1 else 1 :=
    Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  rw [← Fintype.prod_prod_type']
  calc
    _ = ∏ p : Fin r × Fin r, (if p.1 < p.2 then f p.1 p.2 else 1) *
        (if p.2 < p.1 then f p.1 p.2 else 1) := by
      apply prod_congr rfl
      intro ⟨i,j⟩ _
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, h.asymm]
      · simp [h]
      · simp [h, h.ne', h.asymm]
    _ = _ := by
      rw [prod_mul_distrib, hswap, ← prod_filter, ← prod_filter, ← prod_mul_distrib]
      exact prod_subtype _ (by simp) _

private def rowFactor (c : Fin r → Fin r) (z : Fin r → ℂ) (i j : Fin r) : ℤˣ :=
  if c i = i ∧ (z i).re < 0 ∧ c j = j then kpTraceRealSign (z i + z j).re else 1

private theorem row_sign (c : Fin r → Fin r) (hc : Function.Involutive c)
    (z : Fin r → ℂ) (hconj : ∀ i, z (c i) = conj (z i))
    (hn : ∀ i j, i ≠ j → z i + z j ≠ 0) (i : Fin r) :
    (if c i = i ∧ (z i).re < 0 then
        kpTraceRealSign (∏ j, if i = j then 1 else z i + z j).re else 1) =
      ∏ j, if i = j then 1 else rowFactor c z i j := by
  by_cases h : c i = i ∧ (z i).re < 0
  · rw [ite_eq_left h, kpTraceRealSign_prod c hc _ (by
      intro j
      split
      · exact one_ne_zero
      · exact hn _ _ ‹_›) (by
      intro j
      have he : i = c j ↔ i = j :=
        (show i = c j ↔ c i = c j by rw [h.1]).trans hc.injective.eq_iff
      have hi : conj (z i) = z i := (hconj _).symm.trans (congrArg z h.1)
      simp only [he, apply_ite conj, map_one, map_add, hconj, hi])]
    apply prod_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp [kpTraceRealSign]
    · simp [rowFactor, h.1, h.2, hij]
  · rw [ite_eq_right h]
    symm
    apply prod_eq_one
    intro j _
    have hj : ¬ (c i = i ∧ (z i).re < 0 ∧ c j = j) := fun e => h ⟨e.1, e.2.1⟩
    simp [rowFactor, hj]

/-- The sign from a pair of distinct roots. Only negative real pairs and
nonreal conjugate pairs can contribute. -/
def kpTraceRealPairSign (x y : ℂ) : ℤˣ :=
  if conj x = y then kpTraceRealSign x.re
  else if x.im = 0 ∧ y.im = 0 ∧ x.re < 0 ∧ y.re < 0 then -1 else 1

/-- Product of the sign contributions of unordered pairs of roots. -/
def kpTraceRealRootSign (z : Fin r → ℂ) : ℤˣ :=
  ∏ p : KPIndexPair r, kpTraceRealPairSign (z p.val.1) (z p.val.2)

private theorem pair_sign (c : Fin r → Fin r) (hc : Function.Involutive c)
    (z : Fin r → ℂ) (hz : Function.Injective z) (hconj : ∀ i, z (c i) = conj (z i))
    (p : KPIndexPair r) :
    rowFactor c z p.val.1 p.val.2 * rowFactor c z p.val.2 p.val.1 *
      (if KPIndexPair.mapInj c hc.injective p = p then
        kpTraceRealSign (z p.val.1 + z p.val.2).re else 1) =
      kpTraceRealPairSign (z p.val.1) (z p.val.2) := by
  simp only [KPIndexPair.mapInj_fixed_iff hc p]
  rcases p with ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  have hr (k) : (z k).im = 0 ↔ c k = k := by
    rw [← Complex.conj_eq_iff_im, ← hconj, hz.eq_iff]
  simp only [rowFactor, kpTraceRealPairSign, hr, ← hconj, hz.eq_iff, add_comm (z j) (z i)]
  by_cases h : c i = j
  · have he : (z j).re = (z i).re := by rw [← h, hconj, Complex.conj_re]
    have hlt : (z i).re + (z i).re < 0 ↔ (z i).re < 0 := by constructor <;> intro <;> linarith
    simp [h, hij.ne', kpTraceRealSign, he, hlt]
  · by_cases hr : c i = i ∧ c j = j
    · have hmul (u : ℤˣ) : u * u = 1 := by rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
      by_cases hi : (z i).re < 0 <;> by_cases hj : (z j).re < 0
      · simp [hr.1, hr.2, hij.ne, hi, hj, kpTraceRealSign, add_neg hi hj]
      · simp [hr.1, hr.2, hij.ne, hi, hj, hmul]
      · simp [hr.1, hr.2, hij.ne, hi, hj, hmul]
      · simp [hr.1, hr.2, hij.ne, hi, hj, kpTraceRealSign,
          (add_nonneg (le_of_not_gt hi) (le_of_not_gt hj)).not_gt]
    · simp only [h, hr, or_false, ite_false]
      grind

/-- Cancellation between the second entries of the negative real roots
and the product of all pairwise sums. -/
theorem kpTraceRealRootSign_eq (c : Fin r → Fin r) (hc : Function.Involutive c)
    (z : Fin r → ℂ) (hz : Function.Injective z) (hconj : ∀ i, z (c i) = conj (z i))
    (hn : ∀ i j, i ≠ j → z i + z j ≠ 0) :
    (∏ i with (z i).im = 0 ∧ (z i).re < 0,
      kpTraceRealSign (∏ j, if i = j then 1 else z i + z j).re) *
      kpTraceRealSign (∏ p : KPIndexPair r, (z p.val.1 + z p.val.2)).re =
      kpTraceRealRootSign z := by
  have hr (k) : (z k).im = 0 ↔ c k = k := by
    rw [← Complex.conj_eq_iff_im, ← hconj, hz.eq_iff]
  rw [prod_filter]
  simp only [hr, row_sign c hc z hconj hn]
  rw [prod_off_diag, kpTraceRealSign_prod _ (KPIndexPair.mapInj_involutive hc)
    _ (fun p => hn _ _ p.property.ne) (by
      intro p
      simp only [KPIndexPair.mapInj]
      split <;> simp [hconj, add_comm]), ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => pair_sign c hc z hz hconj p

end Langlands.KazhdanPatterson
