import Langlands.Covering.KazhdanPatterson.MatsumotoMatrices

/-!
# Bruhat decompositions under the generators

A decomposition of an invertible matrix `s` over a point `w` of the Weyl set is a pair of upper
unipotent matrices `t, t'` with `s = t · phi w · t'`. This module computes decompositions of
`N_i s`, `s N_j`, `diag(k) s` and `s diag(k)` from one of `s`, following the proof of Milnor,
*Introduction to Algebraic K-Theory*, Lemma 12.7 (printed pp. 114–115): the new point of the
Weyl set is `Lop i w u`, `Rop j w v`, `lmul k w`, `rmul k w`, where `u` and `v` are the
superdiagonal entries of `t` and `t'` at the simple roots; the superdiagonal entries of the new
unipotent factors are recorded through `deltaL`, `deltaR`, `rhoL`, `rhoR`. When `σ⁻¹` inverts
the simple root `i` (resp. `σ` inverts `j`), the superdiagonal entry of `t` (resp. `t'`) does
not depend on the decomposition.
-/

noncomputable section

open scoped Classical

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Equiv TorusExt
open GeneralLinear (monomialRepresentative monomialRepresentative_entry permutation
  upperUnipotent transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {c : SteinbergSymbol F A} {m : ℕ}

local notation "U" => upperUnipotent (m + 1) F

/-- The superdiagonal entry of an upper unipotent matrix at the simple root `i`. -/
def adj (t : U) (i : Fin m) : F := t.val i.castSucc i.succ

theorem adj_mul (t t' : U) (i : Fin m) : adj (t * t') i = adj t i + adj t' i :=
  GeneralLinear.UpperUnipotent.mul_adjacent_entry t t' i

theorem adj_one (i : Fin m) : adj (1 : U) i = 0 := by
  have h := adj_mul (1 : U) 1 i
  rw [one_mul] at h
  exact left_eq_add.mp h

theorem adj_inv (t : U) (i : Fin m) : adj t⁻¹ i = -adj t i := by
  have h := adj_mul t⁻¹ t i
  rw [inv_mul_cancel, adj_one] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

/-- The transvection `e_{ab}(z)` for `a < b`, as an upper unipotent matrix. -/
def tv {a b : Fin (m + 1)} (hab : a < b) (z : F) : U :=
  ⟨transvectionUnit a b hab.ne z, transvectionUnit_mem hab z⟩

theorem adj_tv {a b : Fin (m + 1)} (hab : a < b) (z : F) (i : Fin m) :
    adj (tv hab z) i = if a = i.castSucc ∧ b = i.succ then z else 0 :=
  transvectionUnit_adjacent hab.ne z i

/-- The transvection at the simple root `i`. -/
def tvα (i : Fin m) (z : F) : U := tv (Fin.castSucc_lt_succ (i := i)) z

theorem adj_tvα_self (i : Fin m) (z : F) : adj (tvα i z) i = z := by
  simp [tvα, adj_tv]

theorem tvα_val (i : Fin m) (z : F) :
    (tvα i z).val = transvectionUnit i.castSucc i.succ (castSucc_ne_succ i) z := rfl

/-- `s = t · phi w · t'`. -/
def IsDecomp (s : GeneralLinear (m + 1) F) (w : WSet c m) (t t' : U) : Prop :=
  s = t.val * phi w * t'.val

/-! ### Uniqueness of the superdiagonal entries -/

theorem adj_left_unique {w : WSet c m} {t₁ t₁' t₂ t₂' : U} {s : GeneralLinear (m + 1) F}
    (h₁ : IsDecomp s w t₁ t₁') (h₂ : IsDecomp s w t₂ t₂') {i : Fin m} (hl : LInv i w.2) :
    adj t₁ i = adj t₂ i := by
  have hc : (t₂⁻¹ * t₁).val = phi w * (t₂' * t₁'⁻¹).val * (phi w)⁻¹ := by
    have := h₁.symm.trans h₂
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc (t₂.val)⁻¹ * t₁.val = (t₂.val)⁻¹ * (t₁.val * phi w * t₁'.val) * (t₁'.val)⁻¹ *
          (phi w)⁻¹ := by group
      _ = _ := by rw [this]; group
  have he := congrArg (fun g : GeneralLinear (m + 1) F => g i.castSucc i.succ) hc
  rw [phi, monomial_conj_apply] at he
  have hz : ((t₂' * t₁'⁻¹ : U).val : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      (w.2.symm i.castSucc) (w.2.symm i.succ) = 0 := (t₂' * t₁'⁻¹).property.1 hl
  rw [hz, mul_zero, zero_mul] at he
  have := adj_mul t₂⁻¹ t₁ i
  rw [adj_inv] at this
  unfold adj at this
  rw [he] at this
  unfold adj
  linear_combination -this

theorem adj_right_unique {w : WSet c m} {t₁ t₁' t₂ t₂' : U} {s : GeneralLinear (m + 1) F}
    (h₁ : IsDecomp s w t₁ t₁') (h₂ : IsDecomp s w t₂ t₂') {j : Fin m} (hr : RInv j w.2) :
    adj t₁' j = adj t₂' j := by
  have hc : (t₂' * t₁'⁻¹).val = (phi w)⁻¹ * (t₂⁻¹ * t₁).val * phi w := by
    have := h₁.symm.trans h₂
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc t₂'.val * (t₁'.val)⁻¹ = (phi w)⁻¹ * (t₂.val)⁻¹ * (t₂.val * phi w * t₂'.val) *
          (t₁'.val)⁻¹ := by group
      _ = _ := by rw [← this]; group
  have he := congrArg (fun g : GeneralLinear (m + 1) F => g j.castSucc j.succ) hc
  rw [phi, monomial_inv_conj_apply] at he
  have hz : ((t₂⁻¹ * t₁ : U).val : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      (w.2 j.castSucc) (w.2 j.succ) = 0 := (t₂⁻¹ * t₁).property.1 hr
  rw [hz, mul_zero, zero_mul] at he
  have := adj_mul t₂' t₁'⁻¹ j
  rw [adj_inv] at this
  unfold adj at this
  rw [he] at this
  unfold adj
  linear_combination this

/-! ### Moving transvections across `phi w` -/

theorem phi_mul_transvectionUnit (w : WSet c m) {p q : Fin (m + 1)} (hpq : p ≠ q) (y : F)
    {a b : Fin (m + 1)} (hab : a ≠ b) (ha : w.2 p = a) (hb : w.2 q = b) :
    phi w * transvectionUnit p q hpq y =
      transvectionUnit a b hab (((colScal w p / colScal w q : Fˣ) : F) * y) * phi w := by
  subst ha hb
  have h := monomialRepresentative_conj_transvectionUnit w.2 (colScal w) hpq y
  rw [phi]
  calc monomialRepresentative w.2 (colScal w) * transvectionUnit p q hpq y =
        (monomialRepresentative w.2 (colScal w) * transvectionUnit p q hpq y *
          (monomialRepresentative w.2 (colScal w))⁻¹) * monomialRepresentative w.2 (colScal w) := by
        group
    _ = _ := by rw [h]

theorem diag_conj_mem (d : Fin (m + 1) → Fˣ) (t : U) :
    diagonalUnits d * t.val * (diagonalUnits d)⁻¹ ∈ upperUnipotent (m + 1) F := by
  refine mem_upperUnipotent_of_entries _ (fun a b hba => ?_) (fun a => ?_)
  · rw [← map_inv, GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply]
    have : (t.val : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b = 0 := t.property.1 hba
    rw [this, mul_zero, zero_mul]
  · rw [← map_inv, GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply]
    have : (t.val : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a = 1 := t.property.2 a
    rw [this, mul_one, Pi.inv_apply, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (d a).ne_zero]

theorem diag_inv_conj_mem (d : Fin (m + 1) → Fˣ) (t : U) :
    (diagonalUnits d)⁻¹ * t.val * diagonalUnits d ∈ upperUnipotent (m + 1) F := by
  have := diag_conj_mem d⁻¹ t
  rwa [map_inv, inv_inv] at this

/-! ### The decompositions -/

theorem diag_left_decomp (k : TorusExt c (m + 1)) {s : GeneralLinear (m + 1) F} {w : WSet c m}
    {t t' : U} (h : IsDecomp s w t t') :
    ∃ t₂ : U, IsDecomp (diagonalUnits k.d * s) (lmul k w) t₂ t' := by
  refine ⟨⟨_, diag_conj_mem k.d t⟩, ?_⟩
  unfold IsDecomp
  rw [h, phi_lmul]
  group

theorem diag_right_decomp (k : TorusExt c (m + 1)) {s : GeneralLinear (m + 1) F}
    {w : WSet c m} {t t' : U} (h : IsDecomp s w t t') :
    ∃ t₂ : U, IsDecomp (s * diagonalUnits k.d) (rmul k w) t t₂ := by
  refine ⟨⟨_, diag_inv_conj_mem k.d t'⟩, ?_⟩
  unfold IsDecomp
  rw [h, phi_rmul]
  group

theorem tvα_mul_tvα (i : Fin m) (z z' : F) : tvα i z * tvα i z' = tvα i (z + z') :=
  Subtype.ext (transvectionUnit_mul_same (castSucc_ne_succ i) z z')

theorem eq_mul_tvα (t : U) (i : Fin m) (u : F) : t = t * tvα i (-u) * tvα i u := by
  rw [mul_assoc, tvα_mul_tvα, neg_add_cancel]
  apply Subtype.ext
  simp [tvα_val]

theorem eq_tvα_mul (t : U) (j : Fin m) (v : F) : t = tvα j v * (tvα j (-v) * t) := by
  rw [← mul_assoc, tvα_mul_tvα, add_neg_cancel]
  apply Subtype.ext
  simp [tvα_val]

/-- The decomposition of `N_i s`. -/
theorem left_decomp (i : Fin m) {s : GeneralLinear (m + 1) F} {w : WSet c m} {t t' : U}
    (h : IsDecomp s w t t') :
    ∃ t₂ q : U, IsDecomp (nmat (simpleSwap i) * s) (Lop i w (adj t i)) t₂ (q * t') ∧
      adj t₂ i = rhoL i w (adj t i) ∧ ∀ j, adj q j = deltaL i j w (adj t i) := by
  set u := adj t i with hu_def
  set t₁ : U := t * tvα i (-u) with ht₁_def
  have ht₁ : adj t₁ i = 0 := by rw [ht₁_def, adj_mul, adj_tvα_self, hu_def]; ring
  have hN := nmat_conj_mem t₁.property ht₁
  set t₂₀ : U := ⟨_, hN.1⟩ with ht₂₀
  have ht₂₀a : adj t₂₀ i = 0 := hN.2
  have hs : nmat (simpleSwap i) * s =
      t₂₀.val * (nmat (simpleSwap i) * (tvα i u).val) * phi w * t'.val := by
    rw [h, eq_mul_tvα t i u, ← ht₁_def]
    simp only [Subgroup.coe_mul, ht₂₀]
    group
  have hne := castSucc_ne_succ i
  have hpq : w.2.symm i.castSucc ≠ w.2.symm i.succ := w.2.symm.injective.ne hne
  by_cases hl : LInv i w.2
  · by_cases hu : u = 0
    · refine ⟨t₂₀, 1, ?_, ?_, ?_⟩
      · rw [Lop_neg (fun h => h.2 hu)]
        unfold IsDecomp
        rw [hs, hu, phi_lrefl]
        simp [tvα_val, mul_assoc]
      · rw [ht₂₀a]; simp [rhoL, hu]
      · intro j; rw [adj_one]; simp [deltaL, hu]
    · have hlt : w.2.symm i.succ < w.2.symm i.castSucc := hl
      set y : F := u⁻¹ *
        ((colScal w (w.2.symm i.castSucc) / colScal w (w.2.symm i.succ) : Fˣ) : F) with hy_def
      have hφ := phi_mul_transvectionUnit w hlt.ne y hne.symm (w.2.apply_symm_apply _)
        (w.2.apply_symm_apply _)
      have hy : ((colScal w (w.2.symm i.succ) / colScal w (w.2.symm i.castSucc) : Fˣ) : F) * y =
          u⁻¹ := by
        rw [hy_def, Units.val_div_eq_div_val, Units.val_div_eq_div_val]; field_simp
      rw [hy] at hφ
      have hM1 := nmat_mul_transvectionUnit (F := F) i (Units.mk0 u hu)
      simp only [Units.val_mk0] at hM1
      refine ⟨t₂₀ * tvα i (-u⁻¹), tv hlt y, ?_, ?_, ?_⟩
      · rw [Lop_pos hl hu]
        unfold IsDecomp
        rw [hs, phi_lmul, ell_d]
        calc t₂₀.val * (nmat (simpleSwap i) * (tvα i u).val) * phi w * t'.val
            = t₂₀.val * transvectionUnit i.castSucc i.succ hne (-u⁻¹) *
                diagonalUnits (dpair i (Units.mk0 u hu)⁻¹) *
                (transvectionUnit i.succ i.castSucc hne.symm u⁻¹ * phi w) * t'.val := by
              rw [tvα_val, hM1]; group
          _ = t₂₀.val * transvectionUnit i.castSucc i.succ hne (-u⁻¹) *
                diagonalUnits (dpair i (Units.mk0 u hu)⁻¹) *
                (phi w * transvectionUnit _ _ hlt.ne y) * t'.val := by rw [← hφ]
          _ = _ := by simp only [Subgroup.coe_mul, tvα_val, tv]; group
      · rw [adj_mul, ht₂₀a, adj_tvα_self]; simp [rhoL, hl, hu]
      · intro j
        rw [adj_tv]
        unfold deltaL
        rw [ite_eq_left hl]
        by_cases hj : w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc
        · have e1 : w.2.symm i.succ = j.castSucc := w.2.symm_apply_eq.mpr hj.1.symm
          have e2 : w.2.symm i.castSucc = j.succ := w.2.symm_apply_eq.mpr hj.2.symm
          rw [ite_eq_left ⟨e1, e2⟩, ite_eq_left ⟨hu, hj⟩, hy_def, e1, e2]
        · have : ¬(w.2.symm i.succ = j.castSucc ∧ w.2.symm i.castSucc = j.succ) := by
            rintro ⟨e1, e2⟩
            exact hj ⟨(w.2.symm_apply_eq.mp e1).symm, (w.2.symm_apply_eq.mp e2).symm⟩
          rw [ite_eq_right this, ite_eq_right (fun h => hj h.2)]
  · have hlt : w.2.symm i.castSucc < w.2.symm i.succ := lt_of_le_of_ne (not_lt.mp hl) hpq
    set y : F := u *
      ((colScal w (w.2.symm i.succ) / colScal w (w.2.symm i.castSucc) : Fˣ) : F) with hy_def
    have hφ := phi_mul_transvectionUnit w hlt.ne y hne (w.2.apply_symm_apply _)
      (w.2.apply_symm_apply _)
    have hy : ((colScal w (w.2.symm i.castSucc) / colScal w (w.2.symm i.succ) : Fˣ) : F) * y =
        u := by
      rw [hy_def, Units.val_div_eq_div_val, Units.val_div_eq_div_val]; field_simp
    rw [hy] at hφ
    refine ⟨t₂₀, tv hlt y, ?_, ?_, ?_⟩
    · rw [Lop_neg (fun h => hl h.1)]
      unfold IsDecomp
      rw [hs, phi_lrefl]
      calc t₂₀.val * (nmat (simpleSwap i) * (tvα i u).val) * phi w * t'.val
          = t₂₀.val * nmat (simpleSwap i) *
              (transvectionUnit i.castSucc i.succ hne u * phi w) * t'.val := by
            rw [tvα_val]; group
        _ = t₂₀.val * nmat (simpleSwap i) * (phi w * transvectionUnit _ _ hlt.ne y) * t'.val := by
            rw [← hφ]
        _ = _ := by simp only [Subgroup.coe_mul, tv]; group
    · rw [ht₂₀a]; simp [rhoL, hl]
    · intro j
      rw [adj_tv]
      unfold deltaL
      rw [ite_eq_right hl]
      by_cases hj : w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ
      · have e1 : w.2.symm i.castSucc = j.castSucc := w.2.symm_apply_eq.mpr hj.1.symm
        have e2 : w.2.symm i.succ = j.succ := w.2.symm_apply_eq.mpr hj.2.symm
        rw [ite_eq_left ⟨e1, e2⟩, ite_eq_left hj, hy_def, e1, e2]
      · have : ¬(w.2.symm i.castSucc = j.castSucc ∧ w.2.symm i.succ = j.succ) := by
          rintro ⟨e1, e2⟩
          exact hj ⟨(w.2.symm_apply_eq.mp e1).symm, (w.2.symm_apply_eq.mp e2).symm⟩
        rw [ite_eq_right this, ite_eq_right hj]

/-- The decomposition of `s N_j`. -/
theorem right_decomp (j : Fin m) {s : GeneralLinear (m + 1) F} {w : WSet c m} {t t' : U}
    (h : IsDecomp s w t t') :
    ∃ q t₂ : U, IsDecomp (s * nmat (simpleSwap j)) (Rop j w (adj t' j)) (t * q) t₂ ∧
      adj t₂ j = rhoR j w (adj t' j) ∧ ∀ i, adj q i = deltaR i j w (adj t' j) := by
  set v := adj t' j with hv_def
  set t₁ : U := tvα j (-v) * t' with ht₁_def
  have ht₁ : adj t₁ j = 0 := by rw [ht₁_def, adj_mul, adj_tvα_self, hv_def]; ring
  have hN := nmat_inv_conj_mem t₁.property ht₁
  set t₂₀ : U := ⟨_, hN.1⟩ with ht₂₀
  have ht₂₀a : adj t₂₀ j = 0 := hN.2
  have hs : s * nmat (simpleSwap j) =
      t.val * phi w * ((tvα j v).val * nmat (simpleSwap j)) * t₂₀.val := by
    rw [h, eq_tvα_mul t' j v, ← ht₁_def]
    simp only [Subgroup.coe_mul, ht₂₀]
    group
  have hne := castSucc_ne_succ j
  have hpq : w.2 j.castSucc ≠ w.2 j.succ := w.2.injective.ne hne
  by_cases hr : RInv j w.2
  · by_cases hv : v = 0
    · refine ⟨1, t₂₀, ?_, ?_, ?_⟩
      · rw [Rop_neg (fun h => h.2 hv)]
        unfold IsDecomp
        rw [hs, hv, phi_rrefl]
        simp [tvα_val, mul_assoc]
      · rw [ht₂₀a]; simp [rhoR, hv]
      · intro i; rw [adj_one]; simp [deltaR, hv]
    · have hlt : w.2 j.succ < w.2 j.castSucc := hr
      set y : F := ((colScal w j.succ / colScal w j.castSucc : Fˣ) : F) * v⁻¹ with hy_def
      have hφ := phi_mul_transvectionUnit w hne.symm v⁻¹ hlt.ne rfl rfl
      have hM2 := transvectionUnit_mul_nmat (F := F) j (Units.mk0 v hv)
      simp only [Units.val_mk0] at hM2
      refine ⟨tv hlt y, tvα j (-v⁻¹) * t₂₀, ?_, ?_, ?_⟩
      · rw [Rop_pos hr hv]
        unfold IsDecomp
        rw [hs, phi_rmul, arr_d]
        calc t.val * phi w * ((tvα j v).val * nmat (simpleSwap j)) * t₂₀.val
            = t.val * (phi w * transvectionUnit j.succ j.castSucc hne.symm v⁻¹) *
                diagonalUnits (dpair j (Units.mk0 v hv)) *
                transvectionUnit j.castSucc j.succ hne (-v⁻¹) * t₂₀.val := by
              rw [tvα_val, hM2]; group
          _ = t.val * (transvectionUnit _ _ hlt.ne y * phi w) *
                diagonalUnits (dpair j (Units.mk0 v hv)) *
                transvectionUnit j.castSucc j.succ hne (-v⁻¹) * t₂₀.val := by rw [hφ]
          _ = _ := by simp only [Subgroup.coe_mul, tvα_val, tv]; group
      · rw [adj_mul, ht₂₀a, adj_tvα_self]; simp [rhoR, hr, hv]
      · intro i
        rw [adj_tv]
        unfold deltaR
        rw [ite_eq_left hr]
        by_cases hi : w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc
        · rw [ite_eq_left ⟨hi.2, hi.1⟩, ite_eq_left ⟨hv, hi⟩, hy_def, mul_comm]
        · rw [ite_eq_right (fun h => hi ⟨h.2, h.1⟩), ite_eq_right (fun h => hi h.2)]
  · have hlt : w.2 j.castSucc < w.2 j.succ := lt_of_le_of_ne (not_lt.mp hr) hpq
    set y : F := ((colScal w j.castSucc / colScal w j.succ : Fˣ) : F) * v with hy_def
    have hφ := phi_mul_transvectionUnit w hne v hlt.ne rfl rfl
    refine ⟨tv hlt y, t₂₀, ?_, ?_, ?_⟩
    · rw [Rop_neg (fun h => hr h.1)]
      unfold IsDecomp
      rw [hs, phi_rrefl]
      calc t.val * phi w * ((tvα j v).val * nmat (simpleSwap j)) * t₂₀.val
          = t.val * (phi w * transvectionUnit j.castSucc j.succ hne v) *
              nmat (simpleSwap j) * t₂₀.val := by
            rw [tvα_val]; group
        _ = t.val * (transvectionUnit _ _ hlt.ne y * phi w) * nmat (simpleSwap j) * t₂₀.val := by
            rw [hφ]
        _ = _ := by simp only [Subgroup.coe_mul, tv]; group
    · rw [ht₂₀a]; simp [rhoR, hr]
    · intro i
      rw [adj_tv]
      unfold deltaR
      rw [ite_eq_right hr]
      by_cases hi : w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ
      · rw [ite_eq_left hi, ite_eq_left hi, hy_def, mul_comm]
      · rw [ite_eq_right hi, ite_eq_right hi]

end Langlands.KazhdanPatterson.Matsumoto
