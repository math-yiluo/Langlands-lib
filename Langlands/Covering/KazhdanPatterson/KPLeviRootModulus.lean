import Langlands.Covering.KazhdanPatterson.KPLeviDoubleCosets

/-! # Root products for the surviving parabolic orbits -/

namespace Langlands.KazhdanPatterson

open GeneralLinear Geometric

variable {r : ℕ}

/-- The nonzero off-diagonal positions of the radical with roots `I` inside the Levi
with roots `K`. -/
abbrev leviRadicalEntries (I K : Finset (Fin (r - 1))) (ab : Fin r × Fin r) : Prop :=
  kpBlock K ab.1 = kpBlock K ab.2 ∧ kpBlock I ab.1 < kpBlock I ab.2

/-- The positions of the target radical that also satisfy the zero pattern of the
conjugate of the source parabolic. -/
abbrev orbitRadicalEntries (I J K : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r))
    (ab : Fin r × Fin r) : Prop :=
  leviRadicalEntries J K ab ∧ kpBlock I (w⁻¹ ab.1) ≤ kpBlock I (w⁻¹ ab.2)

/-- The product of weights at the entries in a zero pattern. -/
abbrev entryProduct {G : Type*} [CommMonoid G] (p : Fin r × Fin r → Prop) [DecidablePred p]
    (f : Fin r × Fin r → G) : G :=
  ∏ ab : Subtype p, f ab.val

private theorem entryProduct_ite {G : Type*} [CommMonoid G]
    (p : Fin r × Fin r → Prop) [DecidablePred p] (f : Fin r × Fin r → G) :
    entryProduct p f = ∏ ab : Fin r × Fin r, if p ab then f ab else 1 := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype (Finset.univ.filter p) (by simp) f).symm

private theorem conjugateBlock_lt_iff {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) {a b : Fin r} (hJ : kpBlock J a = kpBlock J b) :
    kpBlock (conjugateRoots I w) a < kpBlock (conjugateRoots I w) b ↔
      kpBlock I (w⁻¹ a) < kpBlock I (w⁻¹ b) := by
  have he := kpBlock_conjugateRoots_iff hw hs a b
  constructor
  · intro hb
    have hlt := IsMinimalRepresentative.inv_lt_of_lt hw hJ (lt_of_kpBlock_lt _ hb)
    exact kpBlock_lt_of_lt_of_ne _ hlt (he.not.mp (ne_of_lt hb))
  · intro hb
    have hlt : w (w⁻¹ a) < w (w⁻¹ b) :=
      (IsMinimalRepresentative.lt_iff_of_kpBlock_eq hw (by simpa using hJ)).mpr
        (lt_of_kpBlock_lt _ hb)
    exact kpBlock_lt_of_lt_of_ne _ (by simpa using hlt) (he.not.mpr (ne_of_lt hb))

/-- Root balance on a diagonal in a surviving orbit. Reverse the positions of those
source roots which point from a later target block to an earlier one. Their weights
are reciprocal to the target radical weights at the reversed positions. -/
theorem leviRadical_entryProduct_balance {I J K : Finset (Fin (r - 1))} (hJK : J ⊆ K)
    (w : KPLeviMinimalReps I J K) (hs : BlocksInto I J w.val)
    {G : Type*} [CommGroup G] (f : Fin r × Fin r → G)
    (hinv : ∀ a b, f (b, a) = (f (a, b))⁻¹) :
    entryProduct (leviRadicalEntries J K) f *
        entryProduct (leviRadicalEntries I K) (fun ab => f (w.val ab.1, w.val ab.2)) =
      (entryProduct (orbitRadicalEntries I J K w.val) f) ^ 2 *
        entryProduct (leviRadicalEntries (conjugateRoots I w.val) J) f := by
  let A (a : Fin r) := kpBlock I (w.val⁻¹ a)
  let B := kpBlock J
  let U (ab : Fin r × Fin r) := kpBlock K ab.1 = kpBlock K ab.2 ∧ A ab.1 < A ab.2
  let V := leviRadicalEntries J K
  let X := orbitRadicalEntries I J K w.val
  let Y (ab : Fin r × Fin r) := V ab ∧ A ab.2 < A ab.1
  let T := leviRadicalEntries (conjugateRoots I w.val) J
  let swap := Equiv.prodComm (Fin r) (Fin r)
  have hK (a : Fin r) : kpBlock K (w.val a) = kpBlock K a := w.property.2 a
  have hsource : entryProduct (leviRadicalEntries I K)
      (fun ab => f (w.val ab.1, w.val ab.2)) = entryProduct U f := by
    simp only [entryProduct_ite]
    apply Fintype.prod_equiv (Equiv.prodCongr w.val w.val)
    rintro ⟨a, b⟩
    change (if leviRadicalEntries I K (a, b) then f (w.val a, w.val b) else 1) =
      (if U (w.val a, w.val b) then f (w.val a, w.val b) else 1)
    simp [leviRadicalEntries, U, A, hK]
  have hV : entryProduct V f = entryProduct X f * entryProduct Y f := by
    simp only [entryProduct_ite, ← Finset.prod_mul_distrib]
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
  have hdisjoint (a b : Fin r) (h : B a ≠ B b) : A a ≠ A b := by
    intro he
    apply h
    simpa [B] using hs (w.val⁻¹ a) (w.val⁻¹ b) he
  have hU : entryProduct U f =
      entryProduct T f * entryProduct X f * entryProduct (Y ∘ swap) f := by
    simp only [entryProduct_ite, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    rintro ⟨a, b⟩ _
    change (if kpBlock K a = kpBlock K b ∧ A a < A b then f (a, b) else 1) =
      (if B a = B b ∧ kpBlock (conjugateRoots I w.val) a <
        kpBlock (conjugateRoots I w.val) b then f (a, b) else 1) *
      (if (kpBlock K a = kpBlock K b ∧ B a < B b) ∧ A a ≤ A b then f (a, b) else 1) *
      (if (kpBlock K b = kpBlock K a ∧ B b < B a) ∧ A a < A b then f (a, b) else 1)
    rcases lt_trichotomy (B a) (B b) with hlt | heq | hgt
    · have hA : A a ≤ A b ↔ A a < A b :=
        ⟨fun h => lt_of_le_of_ne h (hdisjoint a b hlt.ne), le_of_lt⟩
      have hn := not_lt_of_ge hlt.le
      simp [hlt, hlt.ne, hn, hA]
    · have hK' := kpBlock_eq_of_subset hJK heq
      have hA : kpBlock (conjugateRoots I w.val) a < kpBlock (conjugateRoots I w.val) b ↔
          A a < A b := conjugateBlock_lt_iff w.property.1 hs heq
      simp [heq, hK', hA]
    · have hn := not_lt_of_ge hgt.le
      simp [hgt, hgt.ne', hn, eq_comm (a := kpBlock K a)]
  have hswap : entryProduct (Y ∘ swap) f = (entryProduct Y f)⁻¹ := by
    simp only [entryProduct_ite, ← Finset.prod_inv_distrib]
    apply Fintype.prod_equiv swap
    rintro ⟨a, b⟩
    change (if Y (b, a) then f (a, b) else 1) = (if Y (b, a) then f (b, a) else 1)⁻¹
    split_ifs with h
    · rw [hinv a b, inv_inv]
    · exact inv_one.symm
  change entryProduct V f * _ = (entryProduct X f) ^ 2 * entryProduct T f
  rw [hsource, hU, hV, hswap]
  calc
    _ = entryProduct X f * entryProduct X f * entryProduct T f *
        (entryProduct Y f * (entryProduct Y f)⁻¹) := by ac_rfl
    _ = _ := by simp [pow_two]

end Langlands.KazhdanPatterson
