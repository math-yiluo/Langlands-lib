import Langlands.Endoscopy.GenericIntertwining.EvenResidualDiagonal
import Langlands.Endoscopy.GenericIntertwining.SplitBCTorusProof

/-! # The exceptional pair in a residual spectrum of determinant minus one -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Parameter _root_.Matrix
open scoped Classical

namespace EvenResidual

private lemma self_inv {x : ℂ} (hx : x ≠ 0) (he : x⁻¹ = x) : x = 1 ∨ x = -1 := by
  have h := mul_inv_cancel₀ hx
  rw [he] at h
  exact sq_eq_one_iff.mp (by rw [sq, h])

private lemma peel (s : Multiset ℂ) (hc : 3 ≤ s.card) (hp : s.prod = -1)
    (hi : s.map Inv.inv = s) : ∃ x t, s = x ::ₘ x⁻¹ ::ₘ t := by
  by_cases h : ∃ x ∈ s, x⁻¹ ≠ x
  · obtain ⟨x, hx, hne⟩ := h
    have hn : x⁻¹ ∈ s := hi ▸ Multiset.mem_map_of_mem Inv.inv hx
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hn).resolve_left hne)
    exact ⟨x, r, by rw [hr]⟩
  push Not at h
  have signs (x : ℂ) (hx : x ∈ s) : x = 1 ∨ x = -1 := by
    apply self_inv _ (h x hx)
    rintro rfl
    exact (neg_ne_zero.mpr one_ne_zero) (hp.symm.trans (Multiset.prod_eq_zero hx))
  cases s using Multiset.induction_on with
  | empty => simp at hc
  | cons x s _ =>
    cases s using Multiset.induction_on with
    | empty => simp at hc
    | cons y s _ =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      cases s using Multiset.induction_on with
      | empty => simp at hc
      | cons z s _ =>
        have ht : y = x ∨ z = x ∨ z = y := by
          rcases signs x (by simp) with hx' | hx' <;>
            rcases signs y (by simp) with hy' | hy' <;>
            rcases signs z (by simp) with hz' | hz' <;> simp [hx', hy', hz']
        rcases ht with rfl | rfl | rfl
        · exact ⟨y, z ::ₘ s, by rw [hx]⟩
        · exact ⟨z, y ::ₘ s, by rw [hx, Multiset.cons_swap y z]⟩
        · exact ⟨z, x ::ₘ s, by rw [hy, Multiset.cons_swap x z, Multiset.cons_swap x z]⟩

variable {m n : ℕ}

private lemma exceptional (r : Multiset ℂ) (hc : r.card = 2) (hp : r.prod = -1)
    (hi : r.map Inv.inv = r) : r = -1 ::ₘ 1 ::ₘ 0 := by
  cases r using Multiset.induction_on with
  | empty => simp at hc
  | cons x r _ =>
    cases r using Multiset.induction_on with
    | empty => simp at hc
    | cons y r _ =>
      simp only [Multiset.card_cons] at hc
      have hr : r = 0 := Multiset.card_eq_zero.mp (by omega)
      subst r
      simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hp
      have hx : x ≠ 0 := by intro h; simp [h] at hp
      have he : x⁻¹ ∈ x ::ₘ y ::ₘ (0 : Multiset ℂ) :=
        hi ▸ Multiset.mem_map_of_mem Inv.inv (show x ∈ x ::ₘ y ::ₘ (0 : Multiset ℂ) by simp)
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at he
      rcases he with h | h
      · rcases self_inv hx h with rfl | rfl
        · simp at hp
          rw [hp, Multiset.cons_swap]
        · simp at hp
          rw [hp]
      · rw [← h,mul_inv_cancel₀ hx] at hp
        norm_num at hp

private lemma neg_ne {a : Lattice n} (ha : a ≠ 0) : -a ≠ a := by
  intro he
  apply ha
  funext i
  have hi := congrFun he i
  simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
  omega

private lemma assign (p : Lattice n) (s : Finset (Lattice n)) (hps : p ∈ s)
    (hz : 0 ∉ s) (hs : ∀ a ∈ s, -a ∈ s) (r : Multiset ℂ) (hc : s.card = r.card)
    (hp : r.prod = -1) (hi : r.map Inv.inv = r) :
    ∃ t : Lattice n → ℂˣ, t p = 1 ∧ (∀ a, t (-a) = (t a)⁻¹) ∧
      s.val.map (fun i => (t i : ℂ) * (if i = p then -1 else 1)) = r := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    have hpn : -p ≠ p := neg_ne (fun h => hz (h ▸ hps))
    by_cases h : ∃ a ∈ s, a ≠ p ∧ a ≠ -p
    · obtain ⟨a,ha,hap,han⟩ := h
      have hne : -a ≠ a := neg_ne (fun h => hz (h ▸ ha))
      have hnp : -a ≠ p := fun h => han (neg_eq_iff_eq_neg.mp h)
      have hneg := Finset.mem_erase.mpr ⟨hne, hs a ha⟩
      let u := (s.erase a).erase (-a)
      have hu : u ⊂ s := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
      have hs' : ∀ b ∈ u, -b ∈ u := by
        intro b hb
        simp only [u, Finset.mem_erase] at hb ⊢
        exact ⟨fun e => hb.2.1 (neg_injective e), fun e => hb.1 (neg_eq_iff_eq_neg.mp e),
          hs b hb.2.2⟩
      have hval : s.val = a ::ₘ -a ::ₘ u.val := by
        have h₁ : a ::ₘ (s.erase a).val = s.val := Multiset.cons_erase ha
        have h₂ : -a ::ₘ u.val = (s.erase a).val := Multiset.cons_erase hneg
        rw [h₂, h₁]
      have hcard : s.card = u.card + 1 + 1 := by
        change s.val.card = u.val.card + 1 + 1
        rw [hval, Multiset.card_cons, Multiset.card_cons]
      have hpu : p ∈ u := Finset.mem_erase.mpr ⟨hnp.symm, Finset.mem_erase.mpr ⟨hap.symm,hps⟩⟩
      have hcu : 0 < u.card := Finset.card_pos.mpr ⟨p,hpu⟩
      have hzu : 0 ∉ u := fun h => hz (hu.1 h)
      obtain ⟨x, r, rfl⟩ := peel r (by omega) hp hi
      rw [Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc] at hp
      have hx : x ≠ 0 := by intro h; simp [h] at hp
      rw [mul_inv_cancel₀ hx, one_mul] at hp
      rw [Multiset.map_cons, Multiset.map_cons, inv_inv, Multiset.cons_swap x⁻¹ x,
        Multiset.cons_inj_right, Multiset.cons_inj_right] at hi
      simp only [Multiset.card_cons] at hc
      obtain ⟨t, ht, ht', hr⟩ := ih u hu hpu hzu hs' r (by omega) hp hi
      let z := Units.mk0 x hx
      let d (i : Lattice n) := if i = a then z else if i = -a then z⁻¹ else t i
      refine ⟨d, by simp [d, hap.symm, hnp.symm, ht], ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst i
          simp [d, hne]
        by_cases hin : i = -a
        · subst i
          simp [d, hne]
        simp [d, hia, hin, neg_eq_iff_eq_neg, ht']
      · rw [hval, Multiset.map_cons, Multiset.map_cons, ← hr]
        have hda : d a = z := by simp [d]
        have hdn : d (-a) = z⁻¹ := by simp [d, hne]
        rw [hda, hdn, Units.val_inv_eq_inv_val, show z.val = x from rfl,
          ite_eq_right hap, ite_eq_right hnp, mul_one, mul_one]
        congr 2
        apply Multiset.map_congr rfl
        intro i hi
        change i ∈ u at hi
        simp only [u, Finset.mem_erase] at hi
        simp [d, hi.1, hi.2.1]
    · have he : s = {p,-p} := by
        ext b
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hb
          by_cases e : b = p
          · exact Or.inl e
          · exact Or.inr (Classical.byContradiction fun e' => h ⟨b,hb,e,e'⟩)
        · rintro (rfl | rfl)
          · exact hps
          · exact hs p hps
      subst s
      have hcard : r.card = 2 := by simpa [hpn.symm] using hc.symm
      refine ⟨fun _ => 1, rfl, by simp, ?_⟩
      rw [exceptional r hcard hp hi, Finset.insert_val_of_notMem (by simp [hpn.symm])]
      simp [hpn]

private lemma enumerate {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : ι ≃ κ, ∀ i, f i = g (e i) := by
  have count {α : Type} [Fintype α] (u : α → ℂ) (z : ℂ) :
      Fintype.card {i // u i = z} = (Finset.univ.val.map u).count z := by
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    simp only [eq_comm (a := z)]
  let e (z : ℂ) : {i // f i = z} ≃ {j // g j = z} :=
    Fintype.equivOfCardEq (by rw [count, count, h])
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun i => ?_⟩
  exact (e (f i) ⟨i, rfl⟩).property.symm

private lemma roots (C U : ComplexGL m) (hU : U.val.IsUpperTriangular) :
    (C * U * C⁻¹).val.charpoly.roots = Finset.univ.val.map (fun i => U.val i i) := by
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv, charpoly_units_conj,
    charpoly_of_isUpperTriangular _ hU, Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => U.val i i))

private lemma inverse (U : ComplexGL m) (hU : U.val.IsUpperTriangular) :
    (U⁻¹).val.IsUpperTriangular ∧ ∀ i, (U⁻¹).val i i = (U.val i i)⁻¹ := by
  have h : (U⁻¹).val.IsUpperTriangular := by
    let := U.invertible
    simpa only [GeneralLinearGroup.coe_inv] using blockTriangular_inv_of_blockTriangular hU
  refine ⟨h, fun i => ?_⟩
  have he := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ => A i i) U.mul_inv
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_eq_single i] at he
  · exact (inv_eq_of_mul_eq_one_right he).symm
  · intro j hji
    rcases lt_or_gt_of_ne hji with lt | gt
    · rw [hU lt, zero_mul]
    · rw [h gt, mul_zero]

end EvenResidual

open EvenResidual in
theorem evenResidualDiagonal : EvenResidualDiagonalStatement := by
  intro m n A hdet hpoly s hc hz hs p hps
  obtain ⟨C,U,hA,hU⟩ := GLBlocks.triangular_form A
  let d (i : Fin m) := U.val i i
  let r := Finset.univ.val.map d
  have hprod : r.prod = -1 := by
    rw [hA, Units.val_mul, Units.val_mul, det_units_conj, det_of_isUpperTriangular hU] at hdet
    exact hdet
  have hinv : r.map Inv.inv = r := by
    obtain ⟨hV, hdiag⟩ := inverse U hU
    have hi : A⁻¹ = C * U⁻¹ * C⁻¹ := by rw [hA]; group
    change A.val.charpoly = (A⁻¹).val.charpoly at hpoly
    have he := congrArg Polynomial.roots hpoly.symm
    rw [hi, hA, roots C _ hV, roots C _ hU] at he
    simpa only [r, d, Multiset.map_map, Function.comp_def, hdiag] using he
  have hcard : s.card = r.card := by
    rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin, hc]
  obtain ⟨t,hz,ht,hr⟩ := assign p s hps hz hs r hcard hprod hinv
  have he : Finset.univ.val.map d =
      Finset.univ.val.map (fun i : ↥s => (t i.val : ℂ) * (if i.val = p then -1 else 1)) := by
    rw [Finset.univ_eq_attach s]
    change r = s.val.attach.map ((fun i => (t i : ℂ) * (if i = p then -1 else 1)) ∘ Subtype.val)
    rw [← Multiset.map_map, Multiset.attach_map_val, hr]
  obtain ⟨e,he'⟩ := enumerate _ _ he
  exact ⟨t,hz,ht,e,C,U,hA,hU,he'⟩

end Langlands.Endoscopy.GenericIntertwining
