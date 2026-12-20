import Langlands.Endoscopy.Tempered.SplitBCWhittakerRestrictionStatement
import Langlands.Endoscopy.Classical.SplitBCWhittakerProof

/-! # Restriction of the pinned Whittaker datum to standard Levis of split types B and C -/

namespace Langlands.Endoscopy.Tempered

open GeneralLinear Whittaker SplitBC SplitBC.LeviBlocks
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

variable {F : Type u} [Field F] {b : Family} {n : ℕ} (c : EvenOrthogonal.Cuts n)

private theorem leviHom_rev_blockPos (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (k : c.ends) (i j : Fin (c.width k)) :
    (leviHom b c F (a, h)).val (blockPos b c k i).rev (blockPos b c k j).rev =
      ((a k)⁻¹).val j i :=
  (leviHom_apply c a h (.inr (.inr ⟨k, i⟩)) (.inr (.inr ⟨k, j⟩))).trans
    (cellMatrix_apply_eq c a⁻¹ k j i)

private theorem leviHom_zero (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (x y : Index b n) (hxy : cutLabel b c x ≠ cutLabel b c y) :
    (leviHom b c F (a, h)).val x y = 0 :=
  (SelfDualBlocks.mem_leviSubgroup_iff F (cutLabel_monotone c) _).mp
    (leviHom_mem_leviSubgroup c a h) x y hxy

private theorem leviHom_mem_upper_iff (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    leviHom b c F (a, h) ∈ upperUnipotent (size b n) F ↔
      (∀ k, a k ∈ upperUnipotent (c.width k) F) ∧ h ∈ upperUnipotent (size b (n - c.last)) F := by
  constructor
  · intro hu
    constructor
    · intro k
      constructor
      · intro i j hij
        exact (leviHom_blockPos c a h k i j).symm.trans
          (hu.1 (show blockPos b c k j < blockPos b c k i from Nat.add_lt_add_left hij _))
      · intro i
        exact (leviHom_blockPos c a h k i i).symm.trans (hu.2 _)
    · constructor
      · intro x y hyx
        exact (leviHom_middlePos c a h x y).symm.trans
          (hu.1 (show middlePos b c y < middlePos b c x from Nat.add_lt_add_left hyx _))
      · intro x
        exact (leviHom_middlePos c a h x x).symm.trans (hu.2 _)
  · rintro ⟨ha, hh⟩
    have hi (k : c.ends) : (a k)⁻¹ ∈ upperUnipotent (c.width k) F := inv_mem (ha k)
    constructor
    · intro x y hyx
      by_cases he : cutLabel b c x = cutLabel b c y
      · obtain ⟨u, rfl⟩ := cellPos_surjective c x
        rcases u with ⟨k, i⟩ | z | ⟨k, i⟩
        · rw [cutLabel_cellPos_inl] at he
          obtain ⟨j, rfl⟩ := exists_blockPos_of_cutLabel c (k := k) he.symm
          exact (leviHom_blockPos c a h k i j).trans
            ((ha k).1 (show j < i from Nat.lt_of_add_lt_add_left hyx))
        · rw [cutLabel_cellPos_mid] at he
          obtain ⟨w, rfl⟩ := exists_middlePos_of_cutLabel c he.symm
          exact (leviHom_middlePos c a h z w).trans
            (hh.1 (show w < z from Nat.lt_of_add_lt_add_left hyx))
        · rw [cutLabel_cellPos_inr] at he
          have hy : cutLabel b c y.rev = key c k := by rw [cutLabel_isSelfDual, ← he, neg_neg]
          obtain ⟨j, hj⟩ := exists_blockPos_of_cutLabel c (k := k) hy
          have hrev : y = (blockPos b c k j).rev := by rw [hj, Fin.rev_rev]
          subst y
          have hlt : blockPos b c k i < blockPos b c k j := Fin.rev_lt_rev.mp hyx
          exact (leviHom_rev_blockPos c a h k i j).trans
            ((hi k).1 (show i < j from Nat.lt_of_add_lt_add_left hlt))
      · exact leviHom_zero c a h x y he
    · intro x
      obtain ⟨u, rfl⟩ := cellPos_surjective c x
      rcases u with ⟨k, i⟩ | z | ⟨k, i⟩
      · exact (leviHom_blockPos c a h k i i).trans ((ha k).2 i)
      · exact (leviHom_middlePos c a h z z).trans (hh.2 z)
      · exact (leviHom_rev_blockPos c a h k i i).trans ((hi k).2 i)

/-- Split a product on the first `n` rows into the rows of the GL blocks
and the first `n - c.last` rows of the middle block. -/
private theorem prod_rows (f : Fin n → ℂ) (g : ∀ k : c.ends, Fin (c.width k) → ℂ)
    (m : Fin (n - c.last) → ℂ)
    (hg : ∀ k i r, row b r = blockPos b c k i → f r = g k i)
    (hm : ∀ i r, row b r = middlePos b c (row b i) → f r = m i) :
    (∏ r, f r) = (∏ k, ∏ i, g k i) * ∏ i, m i := by
  let e : Cell c ⊕ Fin (n - c.last) → Fin n := Sum.elim
    (fun s => ⟨(blockPos b c s.1 s.2).val, (blockPos_lt_last c _ _).trans_le (last_le c)⟩)
    (fun i => ⟨c.last + i.val, by omega⟩)
  have left (s : Cell c) : row b (e (.inl s)) = blockPos b c s.1 s.2 := rfl
  have right (i : Fin (n - c.last)) :
      row b (e (.inr i)) = middlePos b c (row b i) := rfl
  have he : Function.Bijective e := by
    constructor
    · rintro (s | i) (t | j) h
      · exact congrArg Sum.inl (blockPos_injective c (s := s) (s' := t)
          ((left s).symm.trans ((congrArg (row b) h).trans (left t))))
      · have hlt := blockPos_lt_last (b := b) c s.1 s.2
        have heq : (blockPos b c s.1 s.2).val = c.last + j.val := congrArg Fin.val h
        omega
      · have hlt := blockPos_lt_last (b := b) c t.1 t.2
        have heq : c.last + i.val = (blockPos b c t.1 t.2).val := congrArg Fin.val h
        omega
      · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    · intro r
      by_cases h : r.val < c.last
      · obtain ⟨k, i, hi⟩ := exists_blockPos c (x := row b r) h
        have hval := congrArg Fin.val hi
        exact ⟨.inl ⟨k, i⟩, Fin.ext hval⟩
      · refine ⟨.inr ⟨r.val - c.last, by omega⟩, Fin.ext ?_⟩
        exact Nat.add_sub_of_le (le_of_not_gt h)
  rw [← Fintype.prod_bijective e he (fun x => f (e x)) f (fun _ => rfl),
    Fintype.prod_sum_type, Fintype.prod_sigma]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => hg k i _ (left ⟨k, i⟩))
    (Finset.prod_congr rfl fun i _ => hm i _ (right i))

private theorem block_row (ψ : AddChar F ℂ) (a : c.Blocks F)
    (h : GeneralLinear (size b (n - c.last)) F) (k : c.ends) (i : Fin (c.width k))
    (r : Fin n) (hr : row b r = blockPos b c k i) :
    ψ ((leviHom b c F (a, h)).val (row b r) (nextCol b r)) =
      ∏ j : Fin (c.width k), if j.val = i.val + 1 then ψ ((a k).val i j) else 1 := by
  have hr' : r.val = c.start k + i.val := congrArg Fin.val hr
  by_cases hi : i.val + 1 < c.width k
  · let j : Fin (c.width k) := ⟨i.val + 1, hi⟩
    have hc : nextCol b r = blockPos b c k j := Fin.ext (by
      change r.val + 1 = c.start k + (i.val + 1)
      omega)
    rw [Fintype.prod_eq_single j, ite_eq_left (show j.val = i.val + 1 from rfl), hr, hc]
    · exact congrArg ψ (leviHom_blockPos c a h k i j)
    · intro l hlj
      exact ite_eq_right fun hl => hlj (Fin.ext hl)
  · have hcut : k.val ≤ (nextCol b r).val := by
      change k.val ≤ r.val + 1
      have hw := width_eq c k
      omega
    have hlt := cutLabel_lt_of_end c k.property hcut (blockPos_lt_end (b := b) c k i)
    rw [hr, leviHom_zero c a h _ _ hlt.ne, AddChar.map_zero_eq_one]
    symm
    exact Finset.prod_eq_one fun j _ => ite_eq_right (by omega)

private theorem char_sum (ψ : AddChar F ℂ) {d : ℕ} (f : Fin d → F) :
    ψ (∑ i, f i) = ∏ i, ψ (f i) := by
  change ψ.toMonoidHom (Multiplicative.ofAdd (∑ i, f i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

/-- The pinned datum pulls back to the product datum on the standard Levi. -/
theorem splitBCWhittakerRestriction : SplitBCWhittakerRestrictionStatement.{u} := by
  intro p _ K b n c ψ
  constructor
  · intro a h
    exact leviHom_mem_upper_iff (b := b) c a h.val
  · intro a h hu
    apply Units.ext
    rw [whittaker_val, Units.val_mul, Units.coe_prod, whittaker_val]
    simp only [entrywiseCharacter_apply, char_sum]
    apply prod_rows (b := b) c
    · intro k i r hr
      exact block_row c ψ (fun k => (a k).val) h.val.val k i r hr
    · intro i r hr
      have hr' : r.val = c.last + i.val := congrArg Fin.val hr
      have hc : nextCol b r = middlePos b c (nextCol b i) := Fin.ext (by
        change r.val + 1 = c.last + (i.val + 1)
        omega)
      rw [hr, hc]
      exact congrArg ψ (leviHom_middlePos c (fun k => (a k).val) h.val.val _ _)

end Langlands.Endoscopy.Tempered
