import Langlands.Covering.KazhdanPatterson.MatsumotoWeylSet
import Langlands.Covering.KazhdanPatterson.RootLiftConjugation
import Langlands.Group.GL.UnipotentDoubleCoset
import Langlands.Group.GL.Transvection

/-!
# Matrices for Matsumoto's construction

The point `(h, σ)` of the Weyl set stands for the monomial matrix `phi (h, σ)` with column `k`
equal to `colScal (h, σ) k` times `e_{σ k}`, that is `diag(h) N_σ` for the signed permutation
matrix `N_σ = nmat σ`. This module proves that the operations of the Weyl set model left and
right multiplication by diagonal matrices and by the signed simple reflections, and records
the matrix identities used in the Bruhat decomposition arguments of Milnor,
*Introduction to Algebraic K-Theory*, §12 (proof of Lemma 12.7, printed pp. 114–115):

* conjugation of a matrix by a monomial matrix permutes and rescales its entries;
* conjugation by a simple reflection preserves the upper unipotent matrices whose
  superdiagonal entry at that root vanishes;
* `N_α e_α(u) = e_α(-u⁻¹) d_α(u⁻¹) e_{-α}(u⁻¹)` and `e_β(v) N_β = e_{-β}(v⁻¹) d_β(v) e_β(-v⁻¹)`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Equiv TorusExt
open GeneralLinear (monomialRepresentative monomialRepresentative_entry permutation
  upperUnipotent transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {c : SteinbergSymbol F A} {m : ℕ}

/-! ### Monomial matrices -/

/-- The signed permutation matrix `N_σ`, with column `k` equal to `colSign σ k • e_{σ k}`. For a
simple reflection its block is `[[0, -1], [1, 0]]` (`nmat_simpleSwap_apply`), Milnor's
`m_α(-1)`. -/
def nmat (σ : Perm (Fin (m + 1))) : GeneralLinear (m + 1) F :=
  monomialRepresentative σ (colSign σ)

/-- The monomial matrix `diag(h) N_σ` of a point of the Weyl set. -/
def phi (w : WSet c m) : GeneralLinear (m + 1) F := monomialRepresentative w.2 (colScal w)

theorem entry_apply (g : GeneralLinear (m + 1) F) (a b : Fin (m + 1)) :
    g a b = (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b := rfl

theorem diagonalUnits_eq (d : Fin (m + 1) → Fˣ) :
    diagonalUnits d = monomialRepresentative (1 : Perm (Fin (m + 1))) d := by
  rw [monomialRepresentative, map_one, one_mul]

theorem monomial_conj_apply (σ : Perm (Fin (m + 1))) (μ : Fin (m + 1) → Fˣ)
    (M : GeneralLinear (m + 1) F) (a b : Fin (m + 1)) :
    (monomialRepresentative σ μ * M * (monomialRepresentative σ μ)⁻¹) a b =
      (μ (σ.symm a) : F) * M (σ.symm a) (σ.symm b) * ((μ (σ.symm b))⁻¹ : Fˣ) := by
  rw [monomialRepresentative, mul_inv_rev,
    show permutation (m + 1) F σ * diagonalUnits μ * M *
        ((diagonalUnits μ)⁻¹ * (permutation (m + 1) F σ)⁻¹) =
      permutation (m + 1) F σ * (diagonalUnits μ * M * diagonalUnits μ⁻¹) *
        (permutation (m + 1) F σ)⁻¹ by rw [map_inv]; group,
    GeneralLinear.permutation_conjugate_entry, GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply]
  rfl

theorem monomial_inv_conj_apply (σ : Perm (Fin (m + 1))) (μ : Fin (m + 1) → Fˣ)
    (M : GeneralLinear (m + 1) F) (a b : Fin (m + 1)) :
    ((monomialRepresentative σ μ)⁻¹ * M * monomialRepresentative σ μ) a b =
      ((μ a)⁻¹ : Fˣ) * M (σ a) (σ b) * (μ b : F) := by
  rw [monomialRepresentative, mul_inv_rev,
    show (diagonalUnits μ)⁻¹ * (permutation (m + 1) F σ)⁻¹ * M *
        (permutation (m + 1) F σ * diagonalUnits μ) =
      diagonalUnits μ⁻¹ * ((permutation (m + 1) F σ⁻¹) * M *
        (permutation (m + 1) F σ⁻¹)⁻¹) * diagonalUnits μ by
      rw [map_inv, map_inv, inv_inv]; group,
    GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply, GeneralLinear.permutation_conjugate_entry,
    inv_inv]
  rfl

theorem phi_lmul (k : TorusExt c (m + 1)) (w : WSet c m) :
    phi (lmul k w) = diagonalUnits k.d * phi w := by
  rw [phi, phi, diagonalUnits_eq, mul_monomialRepresentative, one_mul]
  congr 1
  funext j
  simp [colScal, lmul, mul_assoc]

theorem phi_rmul (k : TorusExt c (m + 1)) (w : WSet c m) :
    phi (rmul k w) = phi w * diagonalUnits k.d := by
  rw [phi, phi, diagonalUnits_eq, mul_monomialRepresentative, mul_one]
  congr 1
  funext j
  simp only [colScal, rmul, TorusExt.mul_d, Pi.mul_apply, torusAct_d, Perm.one_apply,
    symm_apply_apply]
  ac_rfl

/-- The sign identity behind `phi_lrefl` (the column form of `N_{s_i} N_σ = ε N_{s_i σ}`). -/
theorem lrefl_sign (i : Fin m) (σ : Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    (if LInv i σ then eps (F := F) i (simpleSwap i (σ k)) else 1) *
      colSign (simpleSwap i * σ) k = colSign (simpleSwap i) (σ k) * colSign σ k := by
  have hne := castSucc_ne_succ i
  have hn' : ∀ a b : Fin (m + 1), σ.symm a < σ.symm b → ¬ σ.symm b < σ.symm a :=
    fun a b h => h.not_gt
  rw [colSign_simpleSwap_mul, colSign_simpleSwap]
  by_cases h₁ : σ k = i.succ
  · have hk : k = σ.symm i.succ := σ.eq_symm_apply.mpr h₁
    rw [h₁, simpleSwap_succ, eps_castSucc]
    by_cases hl : LInv i σ
    · have h' : ¬ σ.symm i.castSucc < k := by rw [hk]; exact hn' _ _ hl
      simp [hl, h']
    · have h' : σ.symm i.castSucc < k := by
        rw [hk]
        exact lt_of_le_of_ne (not_lt.mp hl) (σ.symm.injective.ne hne)
      simp [hl, h']
  · by_cases h₂ : σ k = i.castSucc
    · have hk : k = σ.symm i.castSucc := σ.eq_symm_apply.mpr h₂
      rw [h₂, simpleSwap_castSucc, eps_succ]
      by_cases hl : LInv i σ
      · have h' : σ.symm i.succ < k := by rw [hk]; exact hl
        simp [hl, h', hne]
      · have h' : ¬ σ.symm i.succ < k := by rw [hk]; exact hl
        simp [hl, h', hne]
    · have h₁' : simpleSwap i (σ k) ≠ i.castSucc := fun e => h₁ (by
        rw [← simpleSwap_simpleSwap i (σ k), e, simpleSwap_castSucc])
      have h₂' : simpleSwap i (σ k) ≠ i.succ := fun e => h₂ (by
        rw [← simpleSwap_simpleSwap i (σ k), e, simpleSwap_succ])
      simp [h₁, h₂, eps_of_ne i h₁' h₂']

/-- The sign identity behind `phi_rrefl` (the column form of `N_σ N_{s_j} = N_{σ s_j} ε`). -/
theorem rrefl_sign (j : Fin m) (σ : Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    (if RInv j σ then eps (F := F) j k else 1) * colSign (σ * simpleSwap j) k =
      colSign σ (simpleSwap j k) * colSign (simpleSwap j) k := by
  have hne := castSucc_ne_succ j
  rw [colSign_mul_simpleSwap, colSign_simpleSwap]
  by_cases h₁ : k = j.castSucc
  · subst h₁
    by_cases hr : RInv j σ
    · have hr' : σ j.succ < σ j.castSucc := hr
      simp [hr, hr', eps_castSucc, hne]
    · have hr' : ¬ σ j.succ < σ j.castSucc := hr
      simp [hr, hr', hne]
  · by_cases h₂ : k = j.succ
    · subst h₂
      by_cases hr : RInv j σ
      · have hr' : σ j.succ < σ j.castSucc := hr
        simp [hr, hr'.not_gt, eps_succ, hne.symm]
      · have hr' : ¬ σ j.succ < σ j.castSucc := hr
        have hlt : σ j.castSucc < σ j.succ :=
          lt_of_le_of_ne (not_lt.mp hr') (σ.injective.ne hne)
        simp [hr, hlt, hne.symm]
    · by_cases hr : RInv j σ <;> simp [hr, h₁, h₂, eps_of_ne j h₁ h₂]

theorem phi_lrefl (i : Fin m) (w : WSet c m) :
    phi (lrefl i w) = nmat (simpleSwap i) * phi w := by
  rw [phi, phi, nmat, mul_monomialRepresentative]
  congr 1
  funext k
  have hs := lrefl_sign (F := F) i w.2 k
  have hd : (lrefl i w).1.d ((simpleSwap i * w.2) k) =
      w.1.d (w.2 k) * (if LInv i w.2 then eps i (simpleSwap i (w.2 k)) else 1) := by
    simp only [lrefl, TorusExt.mul_d, Pi.mul_apply, torusAct_d, Perm.mul_apply, simpleSwap_symm,
      simpleSwap_simpleSwap]
    split_ifs <;> simp [htil]
  simp only [colScal, lrefl_snd, Pi.mul_apply]
  rw [hd, mul_assoc, hs]
  ac_rfl

theorem phi_rrefl (j : Fin m) (w : WSet c m) :
    phi (rrefl j w) = phi w * nmat (simpleSwap j) := by
  rw [phi, phi, nmat, mul_monomialRepresentative]
  congr 1
  funext k
  have hs := rrefl_sign (F := F) j w.2 k
  have hd : (rrefl j w).1.d ((w.2 * simpleSwap j) k) =
      w.1.d (w.2 (simpleSwap j k)) * (if RInv j w.2 then eps j k else 1) := by
    simp only [rrefl, TorusExt.mul_d, Pi.mul_apply, Perm.mul_apply]
    split_ifs
    · simp only [torusAct_d, htil, symm_mul_simpleSwap, symm_apply_apply, simpleSwap_simpleSwap]
    · simp
  simp only [colScal, rrefl_snd, Pi.mul_apply]
  rw [hd, mul_assoc, hs]
  ac_rfl

/-! ### Transvections and entries -/

theorem transvectionUnit_apply {a b : Fin (m + 1)} (hab : a ≠ b) (z : F) (p q : Fin (m + 1)) :
    transvectionUnit a b hab z p q = (if p = q then 1 else 0) + if p = a ∧ q = b then z else 0 := by
  change Matrix.transvection a b z p q = _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  congr 1
  by_cases h : p = a ∧ q = b
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

theorem mul_transvectionUnit_apply (M : GeneralLinear (m + 1) F) {p q : Fin (m + 1)}
    (hpq : p ≠ q) (z : F) (a b : Fin (m + 1)) :
    (M * transvectionUnit p q hpq z) a b = M a b + if b = q then M a p * z else 0 := by
  change ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * Matrix.transvection p q z) a b = _
  by_cases hb : b = q
  · subst hb; rw [Matrix.mul_transvection_apply_same, ite_eq_left rfl, mul_comm]
  · rw [Matrix.mul_transvection_apply_of_ne p q a b hb, ite_eq_right hb, add_zero]

theorem transvectionUnit_mul_apply (M : GeneralLinear (m + 1) F) {p q : Fin (m + 1)}
    (hpq : p ≠ q) (z : F) (a b : Fin (m + 1)) :
    (transvectionUnit p q hpq z * M) a b = M a b + if a = p then z * M q b else 0 := by
  change (Matrix.transvection p q z * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) a b = _
  by_cases ha : a = p
  · subst ha; rw [Matrix.transvection_mul_apply_same, ite_eq_left rfl]
  · rw [Matrix.transvection_mul_apply_of_ne p q a b ha, ite_eq_right ha, add_zero]

theorem diagonalUnits_apply (d : Fin (m + 1) → Fˣ) (a b : Fin (m + 1)) :
    diagonalUnits d a b = if a = b then (d a : F) else 0 := by
  change (Matrix.diagonal fun i => (d i : F)) a b = _
  rw [Matrix.diagonal_apply]

theorem mul_diagonalUnits_apply (M : GeneralLinear (m + 1) F) (d : Fin (m + 1) → Fˣ)
    (a b : Fin (m + 1)) : (M * diagonalUnits d) a b = M a b * d b := by
  change ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * Matrix.diagonal fun i => (d i : F)) a b = _
  rw [Matrix.mul_diagonal]

theorem nmat_simpleSwap_apply (i : Fin m) (a b : Fin (m + 1)) :
    nmat (F := F) (simpleSwap i) a b =
      if simpleSwap i b = a then (if b = i.succ then -1 else 1) else 0 := by
  rw [nmat, monomialRepresentative_entry, colSign_simpleSwap]
  split_ifs <;> simp

theorem transvectionUnit_mul_same {a b : Fin (m + 1)} (hab : a ≠ b) (z z' : F) :
    transvectionUnit a b hab z * transvectionUnit a b hab z' =
      transvectionUnit a b hab (z + z') :=
  Units.ext (Matrix.transvection_mul_transvection_same _ _ hab z z')

@[simp] theorem transvectionUnit_zero {a b : Fin (m + 1)} (hab : a ≠ b) :
    transvectionUnit a b hab (0 : F) = 1 :=
  Units.ext (by change Matrix.transvection a b (0 : F) = 1; simp [Matrix.transvection])

theorem transvectionUnit_inv {a b : Fin (m + 1)} (hab : a ≠ b) (z : F) :
    (transvectionUnit a b hab z)⁻¹ = transvectionUnit a b hab (-z) := by
  rw [inv_eq_iff_mul_eq_one, transvectionUnit_mul_same, add_neg_cancel, transvectionUnit_zero]

theorem mem_upperUnipotent_of_entries (g : GeneralLinear (m + 1) F)
    (h₁ : ∀ a b, b < a → g a b = 0) (h₂ : ∀ a, g a a = 1) : g ∈ upperUnipotent (m + 1) F :=
  ⟨fun a b hab => h₁ a b hab, h₂⟩

theorem transvectionUnit_mem {a b : Fin (m + 1)} (hab : a < b) (z : F) :
    transvectionUnit a b hab.ne z ∈ upperUnipotent (m + 1) F := by
  refine mem_upperUnipotent_of_entries _ (fun p q hqp => ?_) (fun p => ?_)
  · rw [transvectionUnit_apply, ite_eq_right (ne_of_lt hqp).symm,
      ite_eq_right (fun h : p = a ∧ q = b => lt_asymm hab (by rw [← h.1, ← h.2]; exact hqp)),
      add_zero]
  · rw [transvectionUnit_apply, ite_eq_left rfl,
      ite_eq_right (fun h : p = a ∧ p = b => hab.ne (h.1.symm.trans h.2)), add_zero]

theorem transvectionUnit_adjacent {a b : Fin (m + 1)} (hab : a ≠ b) (z : F) (i : Fin m) :
    transvectionUnit a b hab z i.castSucc i.succ =
      if a = i.castSucc ∧ b = i.succ then z else 0 := by
  rw [transvectionUnit_apply, ite_eq_right (castSucc_ne_succ i), zero_add]
  by_cases h : a = i.castSucc ∧ b = i.succ
  · rw [ite_eq_left ⟨h.1.symm, h.2.symm⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), ite_eq_right h]

/-! ### Conjugation by the simple reflections -/

/-- Conjugating by `N_i` keeps an upper unipotent matrix upper unipotent if its entry at the
simple root `i` vanishes; the conjugate has entry zero there. -/
theorem nmat_conj_mem {i : Fin m} {t : GeneralLinear (m + 1) F}
    (ht : t ∈ upperUnipotent (m + 1) F) (h0 : t i.castSucc i.succ = 0) :
    nmat (simpleSwap i) * t * (nmat (simpleSwap i))⁻¹ ∈ upperUnipotent (m + 1) F ∧
      ((nmat (simpleSwap i) * t * (nmat (simpleSwap i))⁻¹ : GeneralLinear (m + 1) F)
        i.castSucc i.succ = 0) := by
  have hconj := monomial_conj_apply (simpleSwap i) (colSign (F := F) (simpleSwap i)) t
  simp only [simpleSwap_symm] at hconj
  refine ⟨mem_upperUnipotent_of_entries _ (fun a b hba => ?_) (fun a => ?_), ?_⟩
  · rw [nmat, hconj]
    have hne : a ≠ b := (ne_of_lt hba).symm
    by_cases hlt : simpleSwap i b < simpleSwap i a
    · rw [ht.1 hlt, mul_zero, zero_mul]
    · have hiff := simpleSwap_lt_iff i hne
      have hD : (b = i.succ ∧ a = i.castSucc) ∨ (b = i.castSucc ∧ a = i.succ) := by
        by_contra hc
        exact hlt (hiff.mpr ⟨fun _ => hc, fun _ => hba⟩)
      rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hba (Fin.castSucc_lt_succ (i := i)).not_gt
      · rw [simpleSwap_succ, simpleSwap_castSucc, h0, mul_zero, zero_mul]
  · rw [nmat, hconj, ht.2]
    simp
  · have hz : (t : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ i.castSucc = 0 :=
      ht.1 (Fin.castSucc_lt_succ (i := i))
    rw [nmat, hconj, simpleSwap_castSucc, simpleSwap_succ, hz, mul_zero, zero_mul]

/-- Conjugating by `N_j⁻¹` keeps an upper unipotent matrix upper unipotent if its entry at the
simple root `j` vanishes; the conjugate has entry zero there. -/
theorem nmat_inv_conj_mem {j : Fin m} {t : GeneralLinear (m + 1) F}
    (ht : t ∈ upperUnipotent (m + 1) F) (h0 : t j.castSucc j.succ = 0) :
    (nmat (simpleSwap j))⁻¹ * t * nmat (simpleSwap j) ∈ upperUnipotent (m + 1) F ∧
      (((nmat (simpleSwap j))⁻¹ * t * nmat (simpleSwap j) : GeneralLinear (m + 1) F)
        j.castSucc j.succ = 0) := by
  have hconj := monomial_inv_conj_apply (simpleSwap j) (colSign (F := F) (simpleSwap j)) t
  refine ⟨mem_upperUnipotent_of_entries _ (fun a b hba => ?_) (fun a => ?_), ?_⟩
  · rw [nmat, hconj]
    have hne : a ≠ b := (ne_of_lt hba).symm
    by_cases hlt : simpleSwap j b < simpleSwap j a
    · rw [ht.1 hlt, mul_zero, zero_mul]
    · have hiff := simpleSwap_lt_iff j hne
      have hD : (b = j.succ ∧ a = j.castSucc) ∨ (b = j.castSucc ∧ a = j.succ) := by
        by_contra hc
        exact hlt (hiff.mpr ⟨fun _ => hc, fun _ => hba⟩)
      rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hba (Fin.castSucc_lt_succ (i := j)).not_gt
      · rw [simpleSwap_succ, simpleSwap_castSucc, h0, mul_zero, zero_mul]
  · rw [nmat, hconj, ht.2]
    simp
  · have hz : (t : Matrix (Fin (m + 1)) (Fin (m + 1)) F) j.succ j.castSucc = 0 :=
      ht.1 (Fin.castSucc_lt_succ (i := j))
    rw [nmat, hconj, simpleSwap_castSucc, simpleSwap_succ, hz, mul_zero, zero_mul]

/-! ### The rank-one matrix identities -/

theorem simpleSwap_apply_of_ne (i : Fin m) {x : Fin (m + 1)} (h₁ : x ≠ i.castSucc)
    (h₂ : x ≠ i.succ) : simpleSwap i x = x := Equiv.swap_apply_of_ne_of_ne h₁ h₂

theorem simpleSwap_eq_iff_of_ne (i : Fin m) {x y : Fin (m + 1)} (h₁ : y ≠ i.castSucc)
    (h₂ : y ≠ i.succ) : simpleSwap i x = y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (simpleSwap i) h
    rwa [simpleSwap_simpleSwap, simpleSwap_apply_of_ne i h₁ h₂] at this
  · rintro rfl; exact simpleSwap_apply_of_ne i h₁ h₂

/-- `N_α e_α(u) = e_α(-u⁻¹) d_α(u⁻¹) e_{-α}(u⁻¹)`. -/
theorem nmat_mul_transvectionUnit (i : Fin m) (u : Fˣ) :
    nmat (simpleSwap i) * transvectionUnit i.castSucc i.succ (castSucc_ne_succ i) (u : F) =
      transvectionUnit i.castSucc i.succ (castSucc_ne_succ i) (-(u : F)⁻¹) *
        diagonalUnits (dpair i u⁻¹) *
        transvectionUnit i.succ i.castSucc (castSucc_ne_succ i).symm ((u : F)⁻¹) := by
  have hne := castSucc_ne_succ i
  have hu := u.ne_zero
  ext a b
  rw [← entry_apply, ← entry_apply, mul_transvectionUnit_apply, mul_transvectionUnit_apply,
    mul_diagonalUnits_apply, mul_diagonalUnits_apply, nmat_simpleSwap_apply,
    nmat_simpleSwap_apply, transvectionUnit_apply, transvectionUnit_apply]
  by_cases ha₁ : a = i.castSucc
  · subst ha₁
    by_cases hb₁ : b = i.castSucc
    · subst hb₁; simp [simpleSwap_castSucc, hne, hne.symm]
    · by_cases hb₂ : b = i.succ
      · subst hb₂; simp [simpleSwap_succ, simpleSwap_castSucc, hne, hne.symm]
      · simp [hb₁, hb₂, Ne.symm hb₁, dpair_of_ne i _ hb₁ hb₂, simpleSwap_apply_of_ne i hb₁ hb₂]
  · by_cases ha₂ : a = i.succ
    · subst ha₂
      by_cases hb₁ : b = i.castSucc
      · subst hb₁; simp [simpleSwap_castSucc, hne, hne.symm]
      · by_cases hb₂ : b = i.succ
        · subst hb₂; simp [simpleSwap_succ, simpleSwap_castSucc, hne, hne.symm]
        · simp [hb₁, hb₂, hne.symm, Ne.symm hb₂, dpair_of_ne i _ hb₁ hb₂,
            simpleSwap_apply_of_ne i hb₁ hb₂]
    · have hsa : ∀ x, simpleSwap i x = a ↔ x = a := fun x => simpleSwap_eq_iff_of_ne i ha₁ ha₂
      by_cases hb₁ : b = i.castSucc
      · subst hb₁; simp [hsa, ha₁, ha₂, Ne.symm ha₁, hne]
      · by_cases hb₂ : b = i.succ
        · subst hb₂; simp [hsa, ha₁, ha₂, Ne.symm ha₁, Ne.symm ha₂, hne.symm]
        · by_cases hab : b = a
          · subst hab; simp [hsa, ha₁, ha₂, dpair_of_ne i _ ha₁ ha₂]
          · simp [hsa, hb₁, hb₂, hab, Ne.symm hab, dpair_of_ne i _ hb₁ hb₂]

/-- `e_β(v) N_β = e_{-β}(v⁻¹) d_β(v) e_β(-v⁻¹)`. -/
theorem transvectionUnit_mul_nmat (j : Fin m) (v : Fˣ) :
    transvectionUnit j.castSucc j.succ (castSucc_ne_succ j) (v : F) * nmat (simpleSwap j) =
      transvectionUnit j.succ j.castSucc (castSucc_ne_succ j).symm ((v : F)⁻¹) *
        diagonalUnits (dpair j v) *
        transvectionUnit j.castSucc j.succ (castSucc_ne_succ j) (-(v : F)⁻¹) := by
  have hne := castSucc_ne_succ j
  have hv := v.ne_zero
  ext a b
  rw [← entry_apply, ← entry_apply, transvectionUnit_mul_apply, mul_transvectionUnit_apply,
    mul_diagonalUnits_apply, mul_diagonalUnits_apply, nmat_simpleSwap_apply,
    nmat_simpleSwap_apply, transvectionUnit_apply, transvectionUnit_apply]
  by_cases ha₁ : a = j.castSucc
  · subst ha₁
    by_cases hb₁ : b = j.castSucc
    · subst hb₁; simp [simpleSwap_castSucc, hne, hne.symm]
    · by_cases hb₂ : b = j.succ
      · subst hb₂; simp [simpleSwap_succ, hne, hne.symm]
      · simp [hb₁, hb₂, hne, Ne.symm hb₁, dpair_of_ne j _ hb₁ hb₂,
          simpleSwap_apply_of_ne j hb₁ hb₂]
  · by_cases ha₂ : a = j.succ
    · subst ha₂
      by_cases hb₁ : b = j.castSucc
      · subst hb₁; simp [simpleSwap_castSucc, hne, hne.symm]
      · by_cases hb₂ : b = j.succ
        · subst hb₂; simp [simpleSwap_succ, hne, hne.symm]
        · simp [hb₁, hb₂, hne.symm, Ne.symm hb₂, dpair_of_ne j _ hb₁ hb₂,
            simpleSwap_apply_of_ne j hb₁ hb₂]
    · have hsa : ∀ x, simpleSwap j x = a ↔ x = a := fun x => simpleSwap_eq_iff_of_ne j ha₁ ha₂
      by_cases hb₁ : b = j.castSucc
      · subst hb₁; simp [hsa, ha₁, ha₂, Ne.symm ha₁, hne]
      · by_cases hb₂ : b = j.succ
        · subst hb₂; simp [hsa, ha₁, ha₂, Ne.symm ha₂, hne.symm]
        · by_cases hab : b = a
          · subst hab; simp [hsa, ha₁, ha₂, dpair_of_ne j _ ha₁ ha₂]
          · simp [hsa, ha₁, hb₁, hb₂, hab, Ne.symm hab, dpair_of_ne j _ hb₁ hb₂]

end Langlands.KazhdanPatterson.Matsumoto
