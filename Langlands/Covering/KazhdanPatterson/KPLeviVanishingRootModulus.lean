import Langlands.Covering.KazhdanPatterson.KPLeviRootModulus
import Langlands.Covering.KazhdanPatterson.KPLeviVanishingGeometry

/-! # Root products for an arbitrary parabolic orbit -/

namespace Langlands.KazhdanPatterson

open GeneralLinear Geometric

variable {r : ℕ}

private theorem entryProduct_ite' {G : Type*} [CommMonoid G]
    (p : Fin r × Fin r → Prop) [DecidablePred p] (f : Fin r × Fin r → G) :
    entryProduct p f = ∏ ab : Fin r × Fin r, if p ab then f ab else 1 := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype (Finset.univ.filter p) (by simp) f).symm

variable {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}

/-- Inside one `J`-block, the blocks of `J_w = conjugateRoots (vanishingRoots I J w) w` are
ordered as the `I`-blocks of the preimages under `w`. -/
theorem conjugateVanishingBlock_lt_iff
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) {a b : Fin r}
    (hJ : kpBlock J a = kpBlock J b) :
    kpBlock (conjugateRoots (vanishingRoots I J w) w) a <
        kpBlock (conjugateRoots (vanishingRoots I J w) w) b ↔
      kpBlock I (w⁻¹ a) < kpBlock I (w⁻¹ b) := by
  have hw' := isMinimalRepresentative_vanishingRoots hw
  have he := kpBlock_conjugateRoots_iff hw' blocksInto_vanishingRoots a b
  have hJ' : kpBlock J (w (w⁻¹ a)) = kpBlock J (w (w⁻¹ b)) := by simpa using hJ
  have hv := kpBlock_vanishingRoots_iff hw (w⁻¹ a) (w⁻¹ b)
  constructor
  · intro hb
    have hab := lt_of_kpBlock_lt _ hb
    have hlt := IsMinimalRepresentative.inv_lt_of_lt hw hJ hab
    have hne : kpBlock I (w⁻¹ a) ≠ kpBlock I (w⁻¹ b) := fun h =>
      ne_of_lt hb (he.mpr (hv.mpr ⟨h, hJ'⟩))
    exact kpBlock_lt_of_lt_of_ne I hlt hne
  · intro hb
    have hlt : w⁻¹ a < w⁻¹ b := lt_of_kpBlock_lt _ hb
    have hab : a < b := by
      simpa using (IsMinimalRepresentative.lt_iff_of_kpBlock_eq hw hJ').mpr hlt
    have hne : kpBlock (conjugateRoots (vanishingRoots I J w) w) a ≠
        kpBlock (conjugateRoots (vanishingRoots I J w) w) b := fun h =>
      ne_of_lt hb (hv.mp (he.mp h)).1
    exact kpBlock_lt_of_lt_of_ne _ hab hne

/-- Root balance on a diagonal for an arbitrary minimal representative `w`, with
`I_w = vanishingRoots I J w` and `J_w = conjugateRoots I_w w`. The product of the weights of
the target radical, of the source radical, and of the radical of `I_w` inside `M_I` (the last
two transported by `w`) is the square of the product over the orbit radical times the product
over the radical of `J_w` inside `M_J`. -/
theorem leviRadical_entryProduct_balance_vanishing {K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (hJK : J ⊆ K) (w : KPLeviMinimalReps I J K)
    {G : Type*} [CommGroup G] (f : Fin r × Fin r → G)
    (hinv : ∀ a b, f (b, a) = (f (a, b))⁻¹) :
    entryProduct (leviRadicalEntries J K) f *
        entryProduct (leviRadicalEntries I K) (fun ab => f (w.val ab.1, w.val ab.2)) *
        entryProduct (leviRadicalEntries (vanishingRoots I J w.val) I)
          (fun ab => f (w.val ab.1, w.val ab.2)) =
      (entryProduct (orbitRadicalEntries I J K w.val) f) ^ 2 *
        entryProduct (leviRadicalEntries (conjugateRoots (vanishingRoots I J w.val) w.val) J) f := by
  classical
  have hw := w.property.1
  let Iw := vanishingRoots I J w.val
  let Jw := conjugateRoots Iw w.val
  let A (a : Fin r) := kpBlock I (w.val⁻¹ a)
  let B := kpBlock J
  let C := kpBlock K
  let U (ab : Fin r × Fin r) := C ab.1 = C ab.2 ∧ A ab.1 < A ab.2
  let N (ab : Fin r × Fin r) := A ab.1 = A ab.2 ∧ kpBlock Iw (w.val⁻¹ ab.1) <
    kpBlock Iw (w.val⁻¹ ab.2)
  let V := leviRadicalEntries J K
  let X := orbitRadicalEntries I J K w.val
  let Y (ab : Fin r × Fin r) := V ab ∧ A ab.2 < A ab.1
  let T := leviRadicalEntries Jw J
  let swap := Equiv.prodComm (Fin r) (Fin r)
  have hK (a : Fin r) : kpBlock K (w.val a) = kpBlock K a := w.property.2 a
  have hCA (a b : Fin r) (h : A a = A b) : C a = C b := by
    have h1 := kpBlock_eq_of_subset hIK h
    have ha : kpBlock K a = kpBlock K (w.val⁻¹ a) := by simpa using hK (w.val⁻¹ a)
    have hb : kpBlock K b = kpBlock K (w.val⁻¹ b) := by simpa using hK (w.val⁻¹ b)
    change kpBlock K a = kpBlock K b
    rw [ha, hb]
    exact h1
  have hCB (a b : Fin r) (h : B a = B b) : C a = C b := kpBlock_eq_of_subset hJK h
  have hsource : entryProduct (leviRadicalEntries I K)
      (fun ab => f (w.val ab.1, w.val ab.2)) = entryProduct U f := by
    simp only [entryProduct_ite']
    apply Fintype.prod_equiv (Equiv.prodCongr w.val w.val)
    rintro ⟨a, b⟩
    change (if leviRadicalEntries I K (a, b) then f (w.val a, w.val b) else 1) =
      (if U (w.val a, w.val b) then f (w.val a, w.val b) else 1)
    simp [leviRadicalEntries, U, A, C, hK]
  have hsourceN : entryProduct (leviRadicalEntries Iw I)
      (fun ab => f (w.val ab.1, w.val ab.2)) = entryProduct N f := by
    simp only [entryProduct_ite']
    apply Fintype.prod_equiv (Equiv.prodCongr w.val w.val)
    rintro ⟨a, b⟩
    change (if leviRadicalEntries Iw I (a, b) then f (w.val a, w.val b) else 1) =
      (if N (w.val a, w.val b) then f (w.val a, w.val b) else 1)
    simp [leviRadicalEntries, N, A]
  have hV : entryProduct V f = entryProduct X f * entryProduct Y f := by
    simp only [entryProduct_ite', ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro ab _
    change (if V ab then f ab else 1) =
      (if V ab ∧ A ab.1 ≤ A ab.2 then f ab else 1) *
        (if V ab ∧ A ab.2 < A ab.1 then f ab else 1)
    by_cases h : V ab
    · by_cases hA : A ab.1 ≤ A ab.2
      · have hn := not_lt_of_ge hA
        simp [h, hA, hn]
      · have hlt := lt_of_not_ge hA
        simp [h, hA, hlt]
    · simp [h]
  have hUN : entryProduct U f * entryProduct N f =
      entryProduct T f * entryProduct X f * entryProduct (Y ∘ swap) f := by
    simp only [entryProduct_ite', ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    rintro ⟨a, b⟩ _
    change (if C a = C b ∧ A a < A b then f (a, b) else 1) *
        (if A a = A b ∧ kpBlock Iw (w.val⁻¹ a) < kpBlock Iw (w.val⁻¹ b) then f (a, b) else 1) =
      (if B a = B b ∧ kpBlock Jw a < kpBlock Jw b then f (a, b) else 1) *
      (if (C a = C b ∧ B a < B b) ∧ A a ≤ A b then f (a, b) else 1) *
      (if (C b = C a ∧ B b < B a) ∧ A a < A b then f (a, b) else 1)
    rcases lt_trichotomy (B a) (B b) with hlt | heq | hgt
    · have hT : ¬ (B a = B b ∧ kpBlock Jw a < kpBlock Jw b) := fun h => hlt.ne h.1
      have hY : ¬ ((C b = C a ∧ B b < B a) ∧ A a < A b) := fun h =>
        lt_asymm hlt h.1.2
      by_cases hC : C a = C b
      · have hNiff : (A a = A b ∧ kpBlock Iw (w.val⁻¹ a) < kpBlock Iw (w.val⁻¹ b)) ↔
            A a = A b := by
          refine ⟨fun h => h.1, fun hA => ⟨hA, ?_⟩⟩
          have hab : a ≠ b := fun h => hlt.ne (by rw [h])
          have hne : w.val⁻¹ a ≠ w.val⁻¹ b := fun h => hab (w.val⁻¹.injective h)
          have hle : w.val⁻¹ a < w.val⁻¹ b := by
            refine lt_of_le_of_ne (le_of_not_gt fun hgt' => ?_) hne
            have h2 : b < a := by simpa using IsMinimalRepresentative.lt_of_lt hw hA.symm hgt'
            exact absurd (kpBlock_monotone J h2.le) (not_le_of_gt hlt)
          refine kpBlock_lt_of_lt_of_ne _ hle fun h => hlt.ne ?_
          have h3 := (kpBlock_vanishingRoots_of_eq h).2
          simpa using h3
        by_cases hA : A a < A b
        · simp only [ite_eq_left (show C a = C b ∧ A a < A b from ⟨hC, hA⟩),
            ite_eq_right (fun h => hA.ne (hNiff.mp h)), ite_eq_right hT, ite_eq_right hY,
            ite_eq_left (show (C a = C b ∧ B a < B b) ∧ A a ≤ A b from ⟨⟨hC, hlt⟩, hA.le⟩),
            mul_one, one_mul]
        · by_cases hAe : A a = A b
          · simp only [ite_eq_right (show ¬ (C a = C b ∧ A a < A b) from fun h => hA h.2),
              ite_eq_left (hNiff.mpr hAe), ite_eq_right hT, ite_eq_right hY,
              ite_eq_left (show (C a = C b ∧ B a < B b) ∧ A a ≤ A b from
                ⟨⟨hC, hlt⟩, hAe.le⟩), mul_one, one_mul]
          · have hn : ¬ A a ≤ A b := fun h => (h.lt_or_eq).elim hA hAe
            simp only [ite_eq_right (show ¬ (C a = C b ∧ A a < A b) from fun h => hA h.2),
              ite_eq_right (show ¬ (A a = A b ∧ kpBlock Iw (w.val⁻¹ a) <
                kpBlock Iw (w.val⁻¹ b)) from fun h => hAe h.1), ite_eq_right hT,
              ite_eq_right hY,
              ite_eq_right (show ¬ ((C a = C b ∧ B a < B b) ∧ A a ≤ A b) from
                fun h => hn h.2), mul_one]
      · simp only [ite_eq_right (show ¬ (C a = C b ∧ A a < A b) from fun h => hC h.1),
          ite_eq_right (show ¬ (A a = A b ∧ kpBlock Iw (w.val⁻¹ a) <
            kpBlock Iw (w.val⁻¹ b)) from fun h => hC (hCA a b h.1)), ite_eq_right hT,
          ite_eq_right hY,
          ite_eq_right (show ¬ ((C a = C b ∧ B a < B b) ∧ A a ≤ A b) from
            fun h => hC h.1.1), mul_one]
    · have hX : ¬ ((C a = C b ∧ B a < B b) ∧ A a ≤ A b) := fun h => h.1.2.ne heq
      have hY : ¬ ((C b = C a ∧ B b < B a) ∧ A a < A b) := fun h => h.1.2.ne heq.symm
      have hN : ¬ (A a = A b ∧ kpBlock Iw (w.val⁻¹ a) < kpBlock Iw (w.val⁻¹ b)) := by
        rintro ⟨hA, hlt⟩
        apply hlt.ne
        apply (kpBlock_vanishingRoots_iff hw _ _).mpr
        exact ⟨hA, by simpa using heq⟩
      have hTU : (B a = B b ∧ kpBlock Jw a < kpBlock Jw b) ↔ (C a = C b ∧ A a < A b) :=
        ⟨fun h => ⟨hCB a b heq, (conjugateVanishingBlock_lt_iff hw heq).mp h.2⟩,
          fun h => ⟨heq, (conjugateVanishingBlock_lt_iff hw heq).mpr h.2⟩⟩
      by_cases h : C a = C b ∧ A a < A b
      · simp only [ite_eq_left h, ite_eq_left (hTU.mpr h), ite_eq_right hX, ite_eq_right hY,
          ite_eq_right hN, mul_one]
      · simp only [ite_eq_right h, ite_eq_right (fun h' => h (hTU.mp h')), ite_eq_right hX,
          ite_eq_right hY, ite_eq_right hN, mul_one]
    · have hT : ¬ (B a = B b ∧ kpBlock Jw a < kpBlock Jw b) := fun h => hgt.ne' h.1
      have hX : ¬ ((C a = C b ∧ B a < B b) ∧ A a ≤ A b) := fun h => lt_asymm hgt h.1.2
      have hN : ¬ (A a = A b ∧ kpBlock Iw (w.val⁻¹ a) < kpBlock Iw (w.val⁻¹ b)) := by
        rintro ⟨hA, hlt⟩
        have h1 : w.val⁻¹ a < w.val⁻¹ b := lt_of_kpBlock_lt _ hlt
        have h2 : a < b := by simpa using IsMinimalRepresentative.lt_of_lt hw hA h1
        exact absurd (kpBlock_monotone J h2.le) (not_le_of_gt hgt)
      by_cases h : C a = C b ∧ A a < A b
      · simp only [ite_eq_left h, ite_eq_left (show (C b = C a ∧ B b < B a) ∧ A a < A b from
          ⟨⟨h.1.symm, hgt⟩, h.2⟩), ite_eq_right hT, ite_eq_right hX, ite_eq_right hN,
          mul_one, one_mul]
      · simp only [ite_eq_right h, ite_eq_right (show ¬ ((C b = C a ∧ B b < B a) ∧ A a < A b)
          from fun h' => h ⟨h'.1.1.symm, h'.2⟩), ite_eq_right hT, ite_eq_right hX,
          ite_eq_right hN, mul_one]
  have hswap : entryProduct (Y ∘ swap) f = (entryProduct Y f)⁻¹ := by
    simp only [entryProduct_ite', ← Finset.prod_inv_distrib]
    apply Fintype.prod_equiv swap
    rintro ⟨a, b⟩
    change (if Y (b, a) then f (a, b) else 1) = (if Y (b, a) then f (b, a) else 1)⁻¹
    split_ifs with h
    · rw [hinv a b, inv_inv]
    · exact inv_one.symm
  change entryProduct V f * _ * _ = (entryProduct X f) ^ 2 * entryProduct T f
  rw [hsource, hsourceN, mul_assoc, hUN, hV, hswap]
  calc
    _ = entryProduct X f * entryProduct X f * entryProduct T f *
        (entryProduct Y f * (entryProduct Y f)⁻¹) := by ac_rfl
    _ = _ := by simp [pow_two]

end Langlands.KazhdanPatterson
