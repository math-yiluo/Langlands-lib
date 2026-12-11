import Langlands.Representation.Archimedean.LowestKTypeTransport

/-!
# The Iwasawa decomposition of a lower unipotent rank-one matrix

For `i ≠ j` and `z ∈ ℂ`, with `ρ = √(1 + |z|²)`,
`1 + z E_ji = D · (1 + z̄ E_ij) · κ(z)`, where `D` is diagonal with `ρ⁻¹` at `i` and `ρ` at `j`,
and `κ(z) = 1 + (ρ⁻¹ - 1)(E_ii + E_jj) - (z̄/ρ) E_ij + (z/ρ) E_ji` is unitary.
-/

noncomputable section

open Matrix Finset
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Archimedean.LowestKType

variable {n : ℕ}

/-- `ρ = √(1 + |z|²)`. -/
def rho (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

theorem rho_pos (z : ℂ) : 0 < rho z := Real.sqrt_pos.mpr (by positivity)

theorem rho_sq (z : ℂ) : ((rho z : ℂ)) ^ 2 = 1 + z * conj z := by
  have h : (rho z) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h' : ((rho z : ℝ) : ℂ) ^ 2 = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast h
  rw [h', Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem rho_ne_zero (z : ℂ) : ((rho z : ℂ)) ≠ 0 := by
  exact_mod_cast (rho_pos z).ne'

/-- The unitary factor `κ(z)`. -/
def kap (i j : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + (((rho z : ℂ))⁻¹ - 1) • (single i i 1 + single j j 1) -
    (conj z / (rho z : ℂ)) • single i j 1 + (z / (rho z : ℂ)) • single j i 1

/-- The diagonal factor. -/
def diagFactor (i j : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun a => if a = i then ((rho z : ℂ))⁻¹ else if a = j then (rho z : ℂ) else 1

theorem kap_apply (i j : Fin n) (hij : i ≠ j) (z : ℂ) (a b : Fin n) :
    kap i j z a b =
      if a = i then
        (if b = i then ((rho z : ℂ))⁻¹ else if b = j then -(conj z / (rho z : ℂ)) else 0)
      else if a = j then
        (if b = i then z / (rho z : ℂ) else if b = j then ((rho z : ℂ))⁻¹ else 0)
      else if a = b then 1 else 0 := by
  have hji : j ≠ i := Ne.symm hij
  simp only [kap, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    single_apply, smul_eq_mul]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b a with rfl | hba
    · simp [hji]
    · rcases eq_or_ne b j with rfl | hbj
      · simp [hij, hji]
      · simp [hji, hba, Ne.symm hba, hbj, Ne.symm hbj]
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hai, Ne.symm hai]
      · rcases eq_or_ne b a with rfl | hba
        · simp [hai, Ne.symm hai]
        · simp [hai, Ne.symm hai, hbi, Ne.symm hbi, hba, Ne.symm hba]
    · simp [hai, Ne.symm hai, haj, Ne.symm haj]

theorem transvection_apply' (a b c : Fin n) (x : ℂ) (d : Fin n) :
    Matrix.transvection a b x c d = (if c = d then 1 else 0) + if a = c ∧ b = d then x else 0 := by
  simp [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, single_apply]

/-- **Iwasawa decomposition.** `1 + z E_ji = D (1 + z̄ E_ij) κ(z)`. -/
theorem transvection_eq_iwasawa (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    Matrix.transvection j i z =
      diagFactor i j z * Matrix.transvection i j (conj z) * kap i j z := by
  have hji : j ≠ i := Ne.symm hij
  have hρ := rho_ne_zero z
  have hsq := rho_sq z
  ext a b
  rw [Matrix.mul_assoc, diagFactor, Matrix.diagonal_mul]
  rcases eq_or_ne a i with rfl | hai
  · rw [transvection_mul_apply_same, kap_apply a j hij, kap_apply a j hij]
    rcases eq_or_ne b a with rfl | hba
    · simp only [ite_true, hji, ite_false, transvection_apply', and_true]
      field_simp
      rw [hsq]; ring
    · rcases eq_or_ne b j with rfl | hbj
      · simp [hij, hji, transvection_apply']
        right
        ring
      · simp [hji, hba, hbj, transvection_apply', Ne.symm hba]
  · rw [transvection_mul_apply_of_ne _ _ _ _ hai, kap_apply i j hij]
    rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hai, transvection_apply']
        field_simp
      · rcases eq_or_ne b a with rfl | hba
        · simp [hai, transvection_apply', Ne.symm hai]
          field_simp
        · simp [hai, hbi, hba, transvection_apply', Ne.symm hbi, Ne.symm hba]
    · simp [hai, haj, transvection_apply', Ne.symm haj]

theorem kap_apply_of_ne (i j : Fin n) (hij : i ≠ j) (z : ℂ) (a : Fin n) {c : Fin n}
    (hci : c ≠ i) (hcj : c ≠ j) : kap i j z a c = if a = c then 1 else 0 := by
  rw [kap_apply i j hij]
  rcases eq_or_ne a i with rfl | hai
  · simp [hci, hcj, Ne.symm hci]
  · rcases eq_or_ne a j with rfl | haj
    · simp [hai, hci, hcj, Ne.symm hcj]
    · simp [hai, haj]

theorem sum_split_two {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℂ) :
    ∑ c, f c = f i + f j + ∑ c ∈ (univ.erase i).erase j, f c := by
  rw [← Finset.add_sum_erase univ f (mem_univ i), add_assoc,
    ← Finset.add_sum_erase (univ.erase i) f (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]

/-- `κ(z)` is unitary. -/
theorem kap_mul_star (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    kap i j z * star (kap i j z) = 1 := by
  have hji : j ≠ i := Ne.symm hij
  have hρ := rho_ne_zero z
  have hsq := rho_sq z
  have hρr : conj ((rho z : ℂ)) = (rho z : ℂ) := Complex.conj_ofReal _
  ext a b
  rw [Matrix.mul_apply, sum_split_two hij]
  have hrest : ∑ c ∈ (univ.erase i).erase j, kap i j z a c * star (kap i j z) c b =
      if a = b ∧ a ≠ i ∧ a ≠ j then 1 else 0 := by
    have hterm : ∀ c ∈ (univ.erase i).erase j, kap i j z a c * star (kap i j z) c b =
        if a = c ∧ b = c then 1 else 0 := by
      intro c hc
      have hcj : c ≠ j := (mem_erase.mp hc).1
      have hci : c ≠ i := (mem_erase.mp (mem_erase.mp hc).2).1
      rw [Matrix.star_apply, kap_apply_of_ne i j hij z a hci hcj,
        kap_apply_of_ne i j hij z b hci hcj]
      by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hterm]
    by_cases h : a = b ∧ a ≠ i ∧ a ≠ j
    · obtain ⟨rfl, hai, haj⟩ := h
      rw [Finset.sum_eq_single a]
      · simp [hai, haj]
      · intro c _ hc; simp [Ne.symm hc]
      · intro ha; exact absurd (mem_erase.mpr ⟨haj, mem_erase.mpr ⟨hai, mem_univ a⟩⟩) ha
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcj : c ≠ j := (mem_erase.mp hc).1
      have hci : c ≠ i := (mem_erase.mp (mem_erase.mp hc).2).1
      by_cases hac : a = c
      · by_cases hbc : b = c
        · subst hac; subst hbc; exact absurd ⟨rfl, hci, hcj⟩ h
        · simp [hbc]
      · simp [hac]
  rw [hrest, Matrix.star_apply, Matrix.star_apply, Matrix.one_apply]
  simp only [kap_apply i j hij]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b a with rfl | hba
    · simp [hji]
      field_simp
      rw [hsq]; ring
    · rcases eq_or_ne b j with rfl | hbj
      · simp [hij, hji, hρr]
        try ring
      · simp [hji, hba, hbj, Ne.symm hba]
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hai, hρr]
        ring
      · rcases eq_or_ne b a with rfl | hba
        · simp [hai]
          field_simp
          rw [hsq]; ring
        · simp [hai, hbi, hba, Ne.symm hba]
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hai, haj]
      · rcases eq_or_ne b j with rfl | hbj
        · simp [hai, haj, hbi]
        · simp [hai, haj, hbi, hbj]

theorem kap_mem_unitaryGroup (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    kap i j z ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (kap_mul_star i j hij z)

/-! ## Conjugation by permutations and a triangular factorization -/

theorem permMatrix_mul_apply' (σ : Equiv.Perm (Fin n)) (Y : Matrix (Fin n) (Fin n) ℂ)
    (r c : Fin n) : (σ.permMatrix ℂ * Y) r c = Y (σ r) c := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem mul_permMatrix_symm_apply (σ : Equiv.Perm (Fin n)) (Y : Matrix (Fin n) (Fin n) ℂ)
    (r c : Fin n) : (Y * Equiv.Perm.permMatrix ℂ σ.symm) r c = Y r (σ c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ c)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro k _ hk
    have : ¬ (σ.symm k = c) := by
      intro h; apply hk; rw [← h]; simp
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugating `κ(z)` at `(i, j)` by the permutation matrix of `σ` moves it to
`(σ⁻¹ i, σ⁻¹ j)`. -/
theorem permMatrix_mul_kap_mul (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i ≠ j) (z : ℂ) :
    σ.permMatrix ℂ * kap i j z * Equiv.Perm.permMatrix ℂ σ.symm =
      kap (σ.symm i) (σ.symm j) z := by
  have hij' : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  ext r c
  rw [mul_permMatrix_symm_apply, permMatrix_mul_apply', kap_apply i j hij,
    kap_apply _ _ hij']
  simp only [Equiv.eq_symm_apply, σ.injective.eq_iff]

/-- The upper triangular factor for `p < q`. -/
def upperFactor (p q : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ((rho z : ℂ) - 1) • single p p 1 + (((rho z : ℂ))⁻¹ - 1) • single q q 1 -
    (conj z / (rho z : ℂ)) • single p q 1

theorem upperFactor_apply (p q : Fin n) (hpq : p ≠ q) (z : ℂ) (a b : Fin n) :
    upperFactor p q z a b =
      if a = p then (if b = p then (rho z : ℂ) else if b = q then -(conj z / (rho z : ℂ)) else 0)
      else if a = q then (if b = q then ((rho z : ℂ))⁻¹ else 0)
      else if a = b then 1 else 0 := by
  have hqp : q ≠ p := Ne.symm hpq
  simp only [upperFactor, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, single_apply, smul_eq_mul]
  rcases eq_or_ne a p with rfl | hap
  · rcases eq_or_ne b a with rfl | hba
    · simp [hqp]
    · rcases eq_or_ne b q with rfl | hbq
      · simp [hpq, hba]
      · simp [hba, Ne.symm hba, hbq, Ne.symm hbq]
  · rcases eq_or_ne a q with rfl | haq
    · rcases eq_or_ne b a with rfl | hba
      · simp [hap, Ne.symm hap]
      · simp [hap, Ne.symm hap, hba, Ne.symm hba]
    · simp [hap, Ne.symm hap, haq, Ne.symm haq]

/-- For `p ≠ q`, `κ(z) = B · (1 + z E_qp)` with `B` the upper factor. -/
theorem kap_eq_upperFactor_mul (p q : Fin n) (hpq : p ≠ q) (z : ℂ) :
    kap p q z = upperFactor p q z * Matrix.transvection q p z := by
  have hqp : q ≠ p := Ne.symm hpq
  have hρ := rho_ne_zero z
  have hsq := rho_sq z
  ext a b
  rw [Matrix.mul_apply, sum_split_two hpq, kap_apply p q hpq]
  have hrest : ∑ c ∈ (univ.erase p).erase q, upperFactor p q z a c *
      Matrix.transvection q p z c b = if a = b ∧ a ≠ p ∧ a ≠ q then 1 else 0 := by
    have hterm : ∀ c ∈ (univ.erase p).erase q, upperFactor p q z a c *
        Matrix.transvection q p z c b = if a = c ∧ c = b then 1 else 0 := by
      intro c hc
      have hcq : c ≠ q := (mem_erase.mp hc).1
      have hcp : c ≠ p := (mem_erase.mp (mem_erase.mp hc).2).1
      rw [upperFactor_apply p q hpq, transvection_apply']
      rcases eq_or_ne a p with rfl | hap
      · simp [hcp, hcq, Ne.symm hcp, Ne.symm hcq]
      · rcases eq_or_ne a q with rfl | haq
        · simp [hap, hcq, Ne.symm hcq]
        · by_cases hac : a = c <;> simp [hap, haq, hac, hcp, hcq, Ne.symm hcq]
    rw [Finset.sum_congr rfl hterm]
    by_cases h : a = b ∧ a ≠ p ∧ a ≠ q
    · obtain ⟨rfl, hap, haq⟩ := h
      rw [Finset.sum_eq_single a]
      · simp [hap, haq]
      · intro c _ hc; simp [Ne.symm hc]
      · intro ha; exact absurd (mem_erase.mpr ⟨haq, mem_erase.mpr ⟨hap, mem_univ a⟩⟩) ha
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcq : c ≠ q := (mem_erase.mp hc).1
      have hcp : c ≠ p := (mem_erase.mp (mem_erase.mp hc).2).1
      by_cases hac : a = c
      · by_cases hcb : c = b
        · subst hac; subst hcb; exact absurd ⟨rfl, hcp, hcq⟩ h
        · simp [hcb]
      · simp [hac]
  rw [hrest]
  simp only [upperFactor_apply p q hpq, transvection_apply']
  rcases eq_or_ne a p with rfl | hap
  · rcases eq_or_ne b a with rfl | hba
    · simp [hqp]
      field_simp
      rw [hsq]; ring
    · rcases eq_or_ne b q with rfl | hbq
      · simp [hpq, hqp]
      · simp [hpq, hqp, hba, hbq, Ne.symm hba, Ne.symm hbq]
  · rcases eq_or_ne a q with rfl | haq
    · rcases eq_or_ne b p with rfl | hbp
      · simp [hap, Ne.symm hap]
        field_simp
      · rcases eq_or_ne b a with rfl | hba
        · simp [hap, Ne.symm hap]
        · simp [hap, Ne.symm hap, hbp, hba, Ne.symm hba, Ne.symm hbp]
    · rcases eq_or_ne b p with rfl | hbp
      · simp [hap, haq]
      · rcases eq_or_ne b q with rfl | hbq
        · simp [hap, haq, hbp]
        · simp [hap, haq]

theorem rho_neg_conj (z : ℂ) : rho (-conj z) = rho z := by
  simp [rho, norm_neg]

/-- `κ(z)` at `(p, q)` is `κ(-z̄)` at `(q, p)`. -/
theorem kap_swap (p q : Fin n) (hpq : p ≠ q) (z : ℂ) : kap p q z = kap q p (-conj z) := by
  ext a b
  rw [kap_apply p q hpq, kap_apply q p (Ne.symm hpq), rho_neg_conj]
  rcases eq_or_ne a p with rfl | hap
  · rcases eq_or_ne a q with h | haq
    · exact absurd h hpq
    · simp only [haq, ite_false, ite_true]
      rcases eq_or_ne b a with rfl | hba
      · simp [hpq]
      · rcases eq_or_ne b q with rfl | hbq
        · simp [Ne.symm hpq]
          ring
        · simp [hba, hbq]
  · rcases eq_or_ne a q with rfl | haq
    · simp only [hap, ite_false, ite_true]
      rcases eq_or_ne b a with rfl | hba
      · simp [hap]
      · rcases eq_or_ne b p with rfl | hbp
        · simp [hba]
          ring
        · simp [hba, hbp]
    · simp [hap, haq]

theorem upperFactor_isUpperTriangular {p q : Fin n} (hpq : p < q) (z : ℂ) :
    (upperFactor p q z).IsUpperTriangular := by
  intro a b hab
  have hba : b ≠ a := ne_of_lt hab
  rw [upperFactor_apply p q (ne_of_lt hpq)]
  rcases eq_or_ne a p with rfl | hap
  · have hbq : b ≠ q := fun h => absurd (h ▸ hab) (not_lt.mpr hpq.le)
    simp [hba, hbq]
  · rcases eq_or_ne a q with rfl | haq
    · simp [hap, hba]
    · simp [hap, haq, Ne.symm hba]

theorem upperFactor_diag (p q : Fin n) (hpq : p ≠ q) (z : ℂ) (a : Fin n) :
    upperFactor p q z a a =
      if a = p then (rho z : ℂ) else if a = q then ((rho z : ℂ))⁻¹ else 1 := by
  rw [upperFactor_apply p q hpq]
  rcases eq_or_ne a p with rfl | hap
  · simp
  · rcases eq_or_ne a q with rfl | haq
    · simp [hap]
    · simp [hap, haq]

/-- The antidiagonal permutation matrix. -/
abbrev wZero (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin n))

theorem revPerm_mul_self' : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  ext i; simp [Equiv.Perm.mul_apply]

theorem wZero_mul_self : wZero n * wZero n = 1 := by
  rw [wZero, ← Matrix.permMatrix_mul, revPerm_mul_self', Matrix.permMatrix_one]

theorem wZero_conj_transvection (a b : Fin n) (x : ℂ) :
    wZero n * Matrix.transvection a b x * wZero n =
      Matrix.transvection (Fin.rev a) (Fin.rev b) x := by
  have hsymm : (Fin.revPerm : Equiv.Perm (Fin n)).symm = Fin.revPerm := by
    ext i; simp
  ext r c
  rw [show wZero n * Matrix.transvection a b x * wZero n =
      wZero n * Matrix.transvection a b x * Equiv.Perm.permMatrix ℂ
        (Fin.revPerm : Equiv.Perm (Fin n)).symm by rw [hsymm],
    mul_permMatrix_symm_apply, permMatrix_mul_apply', transvection_apply', transvection_apply']
  simp only [Fin.revPerm_apply, Fin.rev_inj]
  congr 1
  have hiff : (a = r.rev ∧ b = c.rev) ↔ (a.rev = r ∧ b.rev = c) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, Fin.rev_rev], by rw [h2, Fin.rev_rev]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h1, Fin.rev_rev], by rw [← h2, Fin.rev_rev]⟩
  simp only [hiff]

/-! ## The minor monomial on `κ(z) w₀` -/

open ComplexLowestKType ComplexMinorProduct in
theorem transvection_isUpperTriangular {a b : Fin n} (hab : a < b) (x : ℂ) :
    (Matrix.transvection a b x).IsUpperTriangular := by
  intro r s hrs
  rw [transvection_apply']
  have h1 : r ≠ s := (ne_of_lt hrs).symm
  have h2 : ¬ (a = r ∧ b = s) := by
    rintro ⟨rfl, rfl⟩; exact absurd hrs (not_lt.mpr hab.le)
  simp [h1, h2]

open ComplexLowestKType ComplexMinorProduct in
theorem rightChar_transvection (c : Fin n → ℕ) (e : ℤ) {a b : Fin n} (hab : a ≠ b) (x : ℂ) :
    rightChar c e (Matrix.transvection a b x) = 1 := by
  have hdet : (Matrix.transvection a b x).det = 1 := by simp [hab]
  have hdiag : ∀ r, Matrix.transvection a b x r r = 1 := fun r => by
    rw [transvection_apply']
    have : ¬ (a = r ∧ b = r) := fun h => hab (h.1.trans h.2.symm)
    simp [this]
  unfold rightChar
  simp [hdet, hdiag]

theorem prod_upperFactor_diag (c : Fin n → ℕ) (e : ℤ) {p q : Fin n} (hpq : p ≠ q) (z : ℂ) :
    (∏ i, upperFactor p q z i i ^ ComplexMinorProduct.minorWeight c e i) =
      (rho z : ℂ) ^ ComplexMinorProduct.minorWeight c e p *
        ((rho z : ℂ))⁻¹ ^ ComplexMinorProduct.minorWeight c e q := by
  simp only [upperFactor_diag p q hpq]
  have hq : q ∈ univ.erase p := mem_erase.mpr ⟨Ne.symm hpq, mem_univ q⟩
  rw [← Finset.mul_prod_erase univ _ (mem_univ p), ← Finset.mul_prod_erase (univ.erase p) _ hq,
    Finset.prod_eq_one]
  · simp [Ne.symm hpq]
  · intro i hi
    have hiq : i ≠ q := (mem_erase.mp hi).1
    have hip : i ≠ p := (mem_erase.mp (mem_erase.mp hi).2).1
    simp [hip, hiq]

open ComplexLowestKType ComplexMinorProduct in
/-- **The minor monomial on `κ(z) w₀`** for `p < q`: `M(κ(z) w₀) = ρ^{w_p - w_q} M(w₀)`. -/
theorem minorMonomial_kap_mul_wZero (c : Fin n → ℕ) (e : ℤ) {p q : Fin n} (hpq : p < q)
    (z : ℂ) :
    minorMonomial c e (kap p q z * wZero n) =
      (rho z : ℂ) ^ minorWeight c e p * ((rho z : ℂ))⁻¹ ^ minorWeight c e q *
        minorMonomial c e (wZero n) := by
  have hpq' : p ≠ q := ne_of_lt hpq
  have hfac : kap p q z * wZero n =
      upperFactor p q z * (wZero n * Matrix.transvection (Fin.rev q) (Fin.rev p) z) := by
    rw [kap_eq_upperFactor_mul p q hpq', ← wZero_conj_transvection]
    calc upperFactor p q z * Matrix.transvection q p z * wZero n
        = upperFactor p q z * ((wZero n * wZero n) * Matrix.transvection q p z * wZero n) := by
          rw [wZero_mul_self, Matrix.one_mul, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdiag : ∀ i, upperFactor p q z i i ≠ 0 := by
    intro i
    rw [upperFactor_diag p q hpq']
    have hρ := rho_ne_zero z
    split_ifs <;> simp [hρ]
  have hrevlt : Fin.rev q < Fin.rev p := Fin.rev_lt_rev.mpr hpq
  rw [hfac, minorMonomial_upper_mul c e (upperFactor_isUpperTriangular hpq z) hdiag,
    minorMonomial_mul_upper c e _ (transvection_isUpperTriangular hrevlt z),
    rightChar_transvection c e (ne_of_lt hrevlt), mul_one, prod_upperFactor_diag c e hpq']

end Langlands.Archimedean.LowestKType
