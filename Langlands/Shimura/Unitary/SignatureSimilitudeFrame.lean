import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.Analysis.Matrix.PosDef

/-! # Normalized eigenframes of semisimple signature similitudes -/

noncomputable section

open Matrix Polynomial

set_option autoImplicit false

namespace Langlands.Shimura

section Similitude

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}

/-- The pairing rule: in an eigenframe of a similitude, the Hermitian form pairs two
eigenvectors only when the conjugate of the first eigenvalue times the second is the
multiplier. -/
theorem frameGram_eq_zero {J U : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}
    (hA : Aᴴ * J * A = (c : ℂ) • J) (hU : A * U = U * diagonal d) (i j : Fin n)
    (hij : star (d i) * d j ≠ c) : (Uᴴ * J * U) i j = 0 := by
  have hmul : (diagonal d)ᴴ * (Uᴴ * J * U) * diagonal d = (c : ℂ) • (Uᴴ * J * U) := by
    calc (diagonal d)ᴴ * (Uᴴ * J * U) * diagonal d
        = (U * diagonal d)ᴴ * J * (U * diagonal d) := by
          simp only [conjTranspose_mul, mul_assoc]
      _ = (A * U)ᴴ * J * (A * U) := by rw [hU]
      _ = Uᴴ * (Aᴴ * J * A) * U := by simp only [conjTranspose_mul, mul_assoc]
      _ = (c : ℂ) • (Uᴴ * J * U) := by
          rw [hA, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hmul
  simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul] at he
  have : (star (d i) * d j - c) * (Uᴴ * J * U) i j = 0 := by linear_combination he
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hij
  · exact h

end Similitude

section Form

variable {n r : ℕ}

theorem signatureMatrix_conjTranspose (n r : ℕ) :
    (signatureMatrix n r)ᴴ = signatureMatrix n r :=
  signatureMatrix_star n r

theorem signatureMatrix_isHermitian (n r : ℕ) : (signatureMatrix n r).IsHermitian :=
  signatureMatrix_conjTranspose n r

/-- The signature form as a signed sum of squared moduli. -/
theorem re_signatureForm (x : Fin n → ℂ) :
    (star x ⬝ᵥ (signatureMatrix n r *ᵥ x)).re =
      ∑ k, (if k.val < r then 1 else -1) * Complex.normSq (x k) := by
  simp only [signatureMatrix, mulVec_diagonal, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) (x k)),
    Complex.mul_conj]
  split_ifs <;> simp

/-- The signature form is positive on nonzero vectors vanishing in the negative coordinates. -/
theorem re_signatureForm_pos {x : Fin n → ℂ} (hx : x ≠ 0)
    (hneg : ∀ k : Fin n, r ≤ k.val → x k = 0) :
    0 < (star x ⬝ᵥ (signatureMatrix n r *ᵥ x)).re := by
  rw [re_signatureForm]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hkr : k.val < r := by
    by_contra h
    exact hk (hneg k (not_lt.mp h))
  have hterm (j : Fin n) : (if j.val < r then 1 else -1) * Complex.normSq (x j) =
      Complex.normSq (x j) := by
    split_ifs with h
    · ring
    · rw [hneg j (not_lt.mp h), map_zero, mul_zero]
  simp only [hterm]
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ k))

/-- For a Hermitian form with at most one negative square, two independent orthogonal
vectors cannot both have nonpositive norm. -/
theorem false_of_nonpositive_orthogonal_pair (hr : n ≤ r + 1) {v w : Fin n → ℂ}
    (hind : ∀ a b : ℂ, a • v + b • w = 0 → a = 0 ∧ b = 0)
    (hv : (star v ⬝ᵥ (signatureMatrix n r *ᵥ v)).re ≤ 0)
    (hw : (star w ⬝ᵥ (signatureMatrix n r *ᵥ w)).re ≤ 0)
    (hvw : star v ⬝ᵥ (signatureMatrix n r *ᵥ w) = 0) : False := by
  set J := signatureMatrix n r
  have hn : 0 < n := by
    by_contra h0
    have hv0 : v = 0 := funext fun k => absurd k.isLt (by omega)
    have := (hind 1 0 (by simp [hv0])).1
    exact one_ne_zero this
  let l : Fin n := ⟨n - 1, by omega⟩
  have hwv : star w ⬝ᵥ (J *ᵥ v) = 0 := by
    rw [← (signatureMatrix_isHermitian n r).star_dotProduct_mulVec_comm v w, hvw, star_zero]
  obtain ⟨a, b, hab, hl⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * v l + b * w l = 0 := by
    by_cases h : w l = 0 ∧ v l = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h.2]⟩
    · refine ⟨w l, -v l, ?_, by ring⟩
      rcases not_and_or.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (neg_ne_zero.mpr h)
  set x := a • v + b • w with hxdef
  have hx : x ≠ 0 := by
    intro h0
    obtain ⟨ha, hb⟩ := hind a b h0
    rcases hab with h | h
    · exact h ha
    · exact h hb
  have hpos := re_signatureForm_pos (r := r) hx (fun k hk => by
    have hkl : k = l := Fin.ext (by simp only [l]; omega)
    subst hkl
    simpa [x] using hl)
  have hexp : star x ⬝ᵥ (J *ᵥ x) =
      (star a * a) * (star v ⬝ᵥ (J *ᵥ v)) + (star b * b) * (star w ⬝ᵥ (J *ᵥ w)) := by
    simp only [x, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, hvw, hwv, smul_eq_mul]
    ring
  rw [hexp, Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ a),
    mul_comm (starRingEnd ℂ b), Complex.mul_conj, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hpos
  nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b,
    mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg a) hv,
    mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg b) hw]

end Form

section Normalize

/-- A semisimple complex matrix has an invertible matrix of eigenvectors. -/
theorem exists_eigenframe_of_isSemisimple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Module.End.IsSemisimple A.toLin') :
    ∃ (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ),
      A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple A hA
  let j := Pi.basisFun ℂ (Fin n)
  let V := j.toMatrix b
  let _ : Invertible V := j.invertibleToMatrix b
  refine ⟨unitOfInvertible V, d, ?_⟩
  ext i k
  rw [Matrix.mul_diagonal]
  have h := congrFun (hb k) i
  rw [show A.toLin' (b k) = A *ᵥ b k by rfl] at h
  change (A *ᵥ b k) i = d k * b k i at h
  simpa [V, j, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
    mul_comm (d k)] using h

/-- A positive definite Hermitian matrix `G` has an invertible `R` with `Rᴴ G R = 1`
commuting with every matrix that commutes with `G` (the inverse square root of `G`). -/
theorem exists_unit_conjTranspose_mul_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    (hpos : ∀ x : ι → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (G *ᵥ x)).re) :
    ∃ R : (Matrix ι ι ℂ)ˣ, (R : Matrix ι ι ℂ)ᴴ * G * R = 1 ∧
      ∀ X : Matrix ι ι ℂ, X * G = G * X → X * R = R * X := by
  set V : Matrix ι ι ℂ := (hG.eigenvectorUnitary : Matrix ι ι ℂ) with hVdef
  set lam := hG.eigenvalues with hlamdef
  set Λ : Matrix ι ι ℂ := diagonal (fun i => (lam i : ℂ)) with hΛdef
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have hspec : G = V * Λ * star V := hG.spectral_theorem
  have hlam : ∀ i, 0 < lam i := by
    intro i
    rw [hlamdef, hG.eigenvalues_eq i]
    apply hpos
    intro hb
    have h := hG.star_eigenvectorUnitary_mulVec i
    rw [hb, mulVec_zero] at h
    have := congrFun h i
    simp at this
  have hsq : ∀ i, Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
    fun i => Real.mul_self_sqrt (hlam i).le
  have hsq0 : ∀ i, Real.sqrt (lam i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hlam i)).ne'
  set D : Matrix ι ι ℂ := diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) with hDdef
  set D' : Matrix ι ι ℂ := diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) with hD'def
  have hDLD : D * Λ * D = 1 := by
    rw [hDdef, hΛdef, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
      calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
          = lam i / (Real.sqrt (lam i) * Real.sqrt (lam i)) := by ring
        _ = 1 := by rw [hsq i]; exact div_self (hlam i).ne'
    exact_mod_cast this
  have hDD' : D * D' = 1 := by
    rw [hDdef, hD'def, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have : (Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i) = 1 := inv_mul_cancel₀ (hsq0 i)
    exact_mod_cast this
  have hD'D : D' * D = 1 := by
    rw [hDdef, hD'def, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have : Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹ = 1 := mul_inv_cancel₀ (hsq0 i)
    exact_mod_cast this
  have hDh : Dᴴ = D := by
    rw [hDdef, diagonal_conjTranspose]
    congr 1
    funext i
    simp [Complex.conj_ofReal]
  have hVVx : ∀ X : Matrix ι ι ℂ, star V * (V * X) = X := by
    intro X
    rw [← mul_assoc, hVV, one_mul]
  have hGV : G * V = V * Λ := by rw [hspec, mul_assoc, hVV, mul_one]
  have hVG : star V * G = Λ * star V := by
    rw [hspec, ← mul_assoc, ← mul_assoc, hVV, one_mul]
  have hGVx : ∀ X : Matrix ι ι ℂ, G * (V * X) = V * (Λ * X) := by
    intro X
    rw [← mul_assoc, hGV, mul_assoc]
  have hDLDx : ∀ X : Matrix ι ι ℂ, D * (Λ * (D * X)) = X := by
    intro X
    rw [← mul_assoc, ← mul_assoc, hDLD, one_mul]
  set R : Matrix ι ι ℂ := V * D * star V with hRdef
  set R' : Matrix ι ι ℂ := V * D' * star V with hR'def
  have hRR' : R * R' = 1 := by
    rw [hRdef, hR'def]
    simp only [mul_assoc, hVVx]
    rw [← mul_assoc D, hDD', one_mul, hVV']
  have hR'R : R' * R = 1 := by
    rw [hRdef, hR'def]
    simp only [mul_assoc, hVVx]
    rw [← mul_assoc D', hD'D, one_mul, hVV']
  have hRh : Rᴴ = R := by
    rw [hRdef]
    simp only [conjTranspose_mul, hDh, star_eq_conjTranspose, conjTranspose_conjTranspose,
      mul_assoc]
  refine ⟨⟨R, R', hRR', hR'R⟩, ?_, ?_⟩
  · change Rᴴ * G * R = 1
    rw [hRh, hRdef]
    simp only [mul_assoc, hVVx, hGVx, hDLDx]
    exact hVV'
  · intro X hX
    change X * R = R * X
    set Y := star V * X * V with hY
    have hXY : X = V * Y * star V := by
      rw [hY]
      simp only [mul_assoc]
      rw [hVV', mul_one, ← mul_assoc, hVV', one_mul]
    have hYL : Y * Λ = Λ * Y := by
      calc Y * Λ = star V * (X * G) * V := by
            rw [hY, mul_assoc (star V * X), ← hGV]
            simp only [mul_assoc]
        _ = star V * (G * X) * V := by rw [hX]
        _ = Λ * Y := by
            rw [hY, ← mul_assoc (star V) G X, hVG]
            simp only [mul_assoc]
    have hYD : Y * D = D * Y := by
      ext i j
      have hij := congrFun (congrFun hYL i) j
      rw [hΛdef, mul_diagonal, diagonal_mul] at hij
      rw [hDdef, mul_diagonal, diagonal_mul]
      by_cases h : Y i j = 0
      · simp [h]
      · have hl : (lam j : ℂ) = lam i := by
          apply mul_left_cancel₀ h
          rw [hij, mul_comm]
        have hl' : lam j = lam i := Complex.ofReal_injective hl
        rw [hl']
        ring
    calc X * R = V * (Y * D) * star V := by
          rw [hXY, hRdef]
          simp only [mul_assoc, hVVx]
      _ = V * (D * Y) * star V := by rw [hYD]
      _ = R * X := by
          rw [hXY, hRdef]
          simp only [mul_assoc, hVVx]

end Normalize

section Frame

variable {n r : ℕ}

/-- The normalized Gram matrix of a similitude eigenframe with eigenvalues `d` and
multiplier `c`: the identity on the eigenvectors whose eigenvalue has squared modulus
`c`, and the hyperbolic pairing `1` between distinct other eigenvectors. -/
def similitudeFrameGram (c : ℝ) (d : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if Complex.normSq (d i) = c then (if i = j then 1 else 0)
    else if Complex.normSq (d j) = c ∨ i = j then 0 else 1

theorem dotProduct_gram_mulVec (U J : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    star x ⬝ᵥ ((Uᴴ * J * U) *ᵥ y) = star (U *ᵥ x) ⬝ᵥ (J *ᵥ (U *ᵥ y)) := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp only [mulVec_mulVec, mul_assoc]

theorem single_dotProduct_mulVec_single (G : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    star (Pi.single i (1 : ℂ)) ⬝ᵥ (G *ᵥ Pi.single j 1) = G i j := by
  rw [mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

theorem eq_zero_of_unit_mulVec_eq_zero (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {x : Fin n → ℂ}
    (hx : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = 0) : x = 0 := by
  have h := congrArg
    (fun v => ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) hx
  simpa [mulVec_mulVec] using h

theorem star_mul_self_eq_iff (z : ℂ) (c : ℝ) : star z * z = c ↔ Complex.normSq z = c := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_inj]

private theorem eq_of_star_mul_eq {a b : ℂ} {c : ℝ} (hc : c ≠ 0)
    (ha : star a * a = c) (hab : star a * b = c) : b = a := by
  have h0 : star a ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha
    exact hc (by exact_mod_cast ha.symm)
  exact mul_left_cancel₀ h0 (hab.trans ha.symm)

private theorem eq_of_star_mul_eq' {a b : ℂ} {c : ℝ} (hc : c ≠ 0)
    (ha : star a * a = c) (hba : star b * a = c) : b = a := by
  have h0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact hc (by exact_mod_cast ha.symm)
  exact star_injective (mul_right_cancel₀ h0 (hba.trans ha.symm))

/-- Two distinct isotropic, mutually orthogonal columns of an invertible matrix are
impossible for a form with at most one negative square. -/
theorem false_of_isotropic_columns (hr : n ≤ r + 1) (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {k l : Fin n} (hkl : k ≠ l)
    (hk : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) k k = 0)
    (hl : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) l l = 0)
    (hkl0 : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) k l = 0) : False := by
  refine false_of_nonpositive_orthogonal_pair hr (v := (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ
    Pi.single k 1) (w := (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single l 1) ?_ ?_ ?_ ?_
  · intro a b hab
    have h2 : a • Pi.single k (1 : ℂ) + b • Pi.single l 1 = 0 := by
      apply eq_zero_of_unit_mulVec_eq_zero U
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      exact hab
    have hk' := congrFun h2 k
    have hl' := congrFun h2 l
    simp [hkl, hkl.symm] at hk' hl'
    exact ⟨hk', hl'⟩
  · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, hk, Complex.zero_re]
  · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, hl, Complex.zero_re]
  · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single]
    exact hkl0

theorem re_star_dotProduct_self {ι : Type*} [Fintype ι] (y : ι → ℂ) :
    (star y ⬝ᵥ y).re = ∑ k, Complex.normSq (y k) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

end Frame

section FrameStructure

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}

theorem re_star_dotProduct_self_pos {ι : Type*} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) :
    0 < (star y ⬝ᵥ y).re := by
  rw [re_star_dotProduct_self]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (y j)) (Finset.mem_univ k))

/-- In an eigenframe of a similitude, an eigenvector whose eigenvalue does not have
squared modulus equal to the multiplier is isotropic. -/
theorem gram_self_eq_zero
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    {U : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hU : A * U = U * diagonal d) {i : Fin n}
    (hi : Complex.normSq (d i) ≠ c) : (Uᴴ * signatureMatrix n r * U) i i = 0 :=
  frameGram_eq_zero hA hU i i fun h => hi ((star_mul_self_eq_iff _ _).mp h)

/-- The form does not pair an eigenvector with self-paired eigenvalue with one whose
eigenvalue is not self-paired. -/
theorem gram_eq_zero_of_mixed (hc : c ≠ 0)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    {U : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hU : A * U = U * diagonal d) {i j : Fin n}
    (hi : Complex.normSq (d i) = c) (hj : Complex.normSq (d j) ≠ c) :
    (Uᴴ * signatureMatrix n r * U) i j = 0 ∧ (Uᴴ * signatureMatrix n r * U) j i = 0 := by
  have hii : star (d i) * d i = c := (star_mul_self_eq_iff _ _).mpr hi
  refine ⟨frameGram_eq_zero hA hU i j fun h => hj ?_, frameGram_eq_zero hA hU j i fun h => hj ?_⟩
  · rw [eq_of_star_mul_eq hc hii h]
    exact hi
  · rw [eq_of_star_mul_eq' hc hii h]
    exact hi

theorem gram_left_inverse (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * signatureMatrix n r *
      ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) = 1 := by
  simp only [mul_assoc]
  rw [← mul_assoc ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one,
    one_mul, ← mul_assoc (signatureMatrix n r) (signatureMatrix n r), signatureMatrix_sq,
    one_mul, Units.inv_mul]

theorem gram_conjTranspose (U : Matrix (Fin n) (Fin n) ℂ) :
    (Uᴴ * signatureMatrix n r * U)ᴴ = Uᴴ * signatureMatrix n r * U := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, signatureMatrix_conjTranspose,
    mul_assoc]

/-- For a form with at most one negative square, an eigenframe of a similitude has at
most two eigenvectors whose eigenvalue is not self-paired; if there is one, there are
exactly two and the form pairs them. -/
theorem exists_hyperbolic_partner (hr : n ≤ r + 1) (hc : c ≠ 0)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) {i₀ : Fin n}
    (hi₀ : Complex.normSq (d i₀) ≠ c) :
    ∃ i₁, i₁ ≠ i₀ ∧ Complex.normSq (d i₁) ≠ c ∧
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) i₀ i₁ ≠ 0 ∧
      star (d i₀) * d i₁ = c ∧ ∀ k, Complex.normSq (d k) ≠ c → k = i₀ ∨ k = i₁ := by
  set G := (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U with hG
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, G i₁ i₀ ≠ 0 := by
    by_contra! h
    have hz : G *ᵥ Pi.single i₀ 1 = 0 := by
      funext i
      rw [mulVec_single_one]
      exact h i
    have h1 := congrArg (fun v =>
      (((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * signatureMatrix n r *
        ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ v) hz
    simp only [mulVec_mulVec, hG, gram_left_inverse, one_mulVec, mulVec_zero] at h1
    have := congrFun h1 i₀
    simp at this
  have hG' : G i₀ i₁ ≠ 0 := by
    intro h
    apply hi₁
    have : star (G i₀ i₁) = G i₁ i₀ :=
      congrFun (congrFun (gram_conjTranspose (r := r) (U : Matrix (Fin n) (Fin n) ℂ)) i₁) i₀
    rw [h, star_zero] at this
    exact this.symm
  have hpair : star (d i₀) * d i₁ = c := by
    by_contra h
    exact hG' (frameGram_eq_zero hA hU i₀ i₁ h)
  have hii₀ : G i₀ i₀ = 0 := gram_self_eq_zero hA hU hi₀
  have hne : i₁ ≠ i₀ := by
    rintro rfl
    exact hi₁ hii₀
  have hS₁ : Complex.normSq (d i₁) ≠ c := by
    intro h
    exact hi₁ (gram_eq_zero_of_mixed hc hA hU h hi₀).1
  refine ⟨i₁, hne, hS₁, hG', hpair, fun k hk => ?_⟩
  by_contra hk'
  obtain ⟨hk0', hk1'⟩ := not_or.mp hk'
  have hkk : G k k = 0 := gram_self_eq_zero hA hU hk
  have hii₁ : G i₁ i₁ = 0 := gram_self_eq_zero hA hU hS₁
  have hk0 : G k i₀ ≠ 0 := fun h => false_of_isotropic_columns hr U hk0' hkk hii₀ h
  have hk1 : G k i₁ ≠ 0 := fun h => false_of_isotropic_columns hr U hk1' hkk hii₁ h
  have e0 : star (d k) * d i₀ = c := by
    by_contra h
    exact hk0 (frameGram_eq_zero hA hU k i₀ h)
  have e1 : star (d k) * d i₁ = c := by
    by_contra h
    exact hk1 (frameGram_eq_zero hA hU k i₁ h)
  have e2 : star (d i₁) * d i₀ = c := by
    by_contra h
    exact hi₁ (frameGram_eq_zero hA hU i₁ i₀ h)
  have hd0 : d i₀ ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact hc (by exact_mod_cast e0.symm)
  have hkd : d k = d i₁ := star_injective (mul_right_cancel₀ hd0 (e0.trans e2.symm))
  rw [hkd] at e1
  exact hS₁ ((star_mul_self_eq_iff _ _).mp e1)

/-- For a positive definite form, every eigenvalue of a similitude is self-paired. -/
theorem normSq_eq_of_definite (hr : n ≤ r)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) (i : Fin n) :
    Complex.normSq (d i) = c := by
  by_contra hi
  have h0 := gram_self_eq_zero hA hU hi
  have hv : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1 ≠ 0 := by
    intro h
    have := congrFun (eq_zero_of_unit_mulVec_eq_zero U h) i
    simp at this
  have hpos := re_signatureForm_pos (r := r) hv
    (fun k hk => absurd (lt_of_lt_of_le k.isLt hr) (not_lt.mpr hk))
  rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, h0, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- The form is positive definite on the span of the self-paired eigenvectors when the
ambient form is positive definite or some index is not self-paired. -/
theorem gram_re_pos_of_selfPaired (hr : n ≤ r + 1) (hc : c ≠ 0)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d)
    (hne : n ≤ r ∨ ∃ i, Complex.normSq (d i) ≠ c) {x : Fin n → ℂ} (hx : x ≠ 0)
    (hxS : ∀ k, Complex.normSq (d k) ≠ c → x k = 0) :
    0 < (star x ⬝ᵥ (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r *
      (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x)).re := by
  have hv : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x ≠ 0 :=
    fun h => hx (eq_zero_of_unit_mulVec_eq_zero U h)
  rcases hne with hnr | ⟨i₀, hi₀⟩
  · rw [dotProduct_gram_mulVec]
    exact re_signatureForm_pos hv
      (fun k hk => absurd (lt_of_lt_of_le k.isLt hnr) (not_lt.mpr hk))
  · by_contra hle
    rw [dotProduct_gram_mulVec] at hle
    refine false_of_nonpositive_orthogonal_pair hr (v := (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)
      (w := (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i₀ 1) ?_ (not_lt.mp hle) ?_ ?_
    · intro a b hab
      have h2 : a • x + b • Pi.single i₀ (1 : ℂ) = 0 := by
        apply eq_zero_of_unit_mulVec_eq_zero U
        rw [mulVec_add, mulVec_smul, mulVec_smul]
        exact hab
      have hb : b = 0 := by
        have := congrFun h2 i₀
        simpa [hxS i₀ hi₀] using this
      refine ⟨?_, hb⟩
      rw [hb, zero_smul, add_zero] at h2
      exact (smul_eq_zero.mp h2).resolve_right hx
    · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single,
        gram_self_eq_zero hA hU hi₀, Complex.zero_re]
    · rw [← dotProduct_gram_mulVec, mulVec_single_one]
      unfold dotProduct
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : Complex.normSq (d k) = c
      · change star (x k) *
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) k i₀ = 0
        rw [(gram_eq_zero_of_mixed hc hA hU hk hi₀).1, mul_zero]
      · rw [Pi.star_apply, hxS k hk, star_zero, zero_mul]

end FrameStructure

section FrameMain

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}

/-- An eigenframe of a similitude can be chosen so that the form is the identity on the
self-paired eigenvectors and pairs them with no other eigenvector. -/
theorem exists_selfPaired_orthonormal_frame (hr : n ≤ r + 1) (hc : c ≠ 0)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (U₀ : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU₀ : A * (U₀ : Matrix (Fin n) (Fin n) ℂ) = U₀ * diagonal d)
    (hne : n ≤ r ∨ ∃ i, Complex.normSq (d i) ≠ c) :
    ∃ U : (Matrix (Fin n) (Fin n) ℂ)ˣ, A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d ∧
      ∀ i j, (Complex.normSq (d i) = c ∨ Complex.normSq (d j) = c) →
        ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) i j =
          if i = j then 1 else 0 := by
  classical
  set G : Matrix (Fin n) (Fin n) ℂ :=
    (U₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U₀ with hG
  set p : Fin n → ℂ := fun i => if Complex.normSq (d i) = c then 1 else 0 with hp
  set q : Fin n → ℂ := fun i => if Complex.normSq (d i) = c then 0 else 1 with hq
  set P : Matrix (Fin n) (Fin n) ℂ := diagonal p with hP
  set Q : Matrix (Fin n) (Fin n) ℂ := diagonal q with hQ
  have hPP : P * P = P := by
    rw [hP, diagonal_mul_diagonal]; congr 1; funext i; simp only [hp]; split_ifs <;> simp
  have hQQ : Q * Q = Q := by
    rw [hQ, diagonal_mul_diagonal]; congr 1; funext i; simp only [hq]; split_ifs <;> simp
  have hPQ : P * Q = 0 := by
    rw [hP, hQ, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; funext i
    simp only [hp, hq]; split_ifs <;> simp
  have hQP : Q * P = 0 := by
    rw [hP, hQ, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; funext i
    simp only [hp, hq]; split_ifs <;> simp
  have hPQ1 : P + Q = 1 := by
    rw [hP, hQ, diagonal_add, ← diagonal_one]; congr 1; funext i
    simp only [hp, hq]; split_ifs <;> simp
  have hPh : Pᴴ = P := by
    rw [hP, diagonal_conjTranspose]; congr 1; funext i
    simp only [hp, Pi.star_apply]; split_ifs <;> simp
  have hQh : Qᴴ = Q := by
    rw [hQ, diagonal_conjTranspose]; congr 1; funext i
    simp only [hq, Pi.star_apply]; split_ifs <;> simp
  have hGh : Gᴴ = G := gram_conjTranspose (r := r) _
  have hPPx : ∀ X : Matrix (Fin n) (Fin n) ℂ, P * (P * X) = P * X := fun X => by
    rw [← mul_assoc, hPP]
  have hPQx : ∀ X : Matrix (Fin n) (Fin n) ℂ, P * (Q * X) = 0 := fun X => by
    rw [← mul_assoc, hPQ, zero_mul]
  have hQPx : ∀ X : Matrix (Fin n) (Fin n) ℂ, Q * (P * X) = 0 := fun X => by
    rw [← mul_assoc, hQP, zero_mul]
  have hQQx : ∀ X : Matrix (Fin n) (Fin n) ℂ, Q * (Q * X) = Q * X := fun X => by
    rw [← mul_assoc, hQQ]
  have hPGQ : P * G * Q = 0 := by
    ext i j
    rw [hP, hQ]
    simp only [mul_diagonal, diagonal_mul, Matrix.zero_apply, hp, hq]
    by_cases hi : Complex.normSq (d i) = c
    · by_cases hj : Complex.normSq (d j) = c
      · simp [hi, hj]
      · have h0 : G i j = 0 := (gram_eq_zero_of_mixed hc hA hU₀ hi hj).1
        simp [hi, hj, h0]
    · simp [hi]
  have hPG : P * G = P * G * P := by
    calc P * G = P * G * (P + Q) := by rw [hPQ1, mul_one]
      _ = P * G * P := by rw [mul_add, hPGQ, add_zero]
  set G' : Matrix (Fin n) (Fin n) ℂ := P * G * P + Q with hG'
  have hG'h : G'.IsHermitian := by
    change G'ᴴ = G'
    rw [hG']
    simp only [conjTranspose_add, conjTranspose_mul, hPh, hQh, hGh, mul_assoc]
  have hpos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (G' *ᵥ x)).re := by
    intro x hx
    have h1 : star x ⬝ᵥ (G' *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (G *ᵥ (P *ᵥ x)) +
        star (Q *ᵥ x) ⬝ᵥ (1 *ᵥ (Q *ᵥ x)) := by
      rw [← dotProduct_gram_mulVec, ← dotProduct_gram_mulVec, ← dotProduct_add, ← add_mulVec,
        hPh, hQh, mul_one, hQQ, hG']
    rw [h1, Complex.add_re, one_mulVec]
    by_cases hPx : P *ᵥ x = 0
    · have hQx : Q *ᵥ x = x := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M *ᵥ x) hPQ1
        simp only [add_mulVec, one_mulVec, hPx, zero_add] at h
        exact h
      rw [hPx, hQx, mulVec_zero, dotProduct_zero, Complex.zero_re, zero_add]
      exact re_star_dotProduct_self_pos hx
    · have h2 : 0 < (star (P *ᵥ x) ⬝ᵥ (G *ᵥ (P *ᵥ x))).re :=
        gram_re_pos_of_selfPaired hr hc hA U₀ hU₀ hne hPx fun k hk => by
          rw [hP, mulVec_diagonal]
          simp [hp, hk]
      have h3 : 0 ≤ (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)).re := by
        rw [re_star_dotProduct_self]
        exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
      linarith
  obtain ⟨R, hR, hRc⟩ := exists_unit_conjTranspose_mul_mul_eq_one hG'h hpos
  have hPG' : P * G' = G' * P := by
    simp only [hG', mul_add, add_mul, mul_assoc, hPPx, hPQ, hQP, hPP, add_zero]
  have hDQ : diagonal d * Q = Q * diagonal d := by
    rw [hQ, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
  have hDPGP : diagonal d * (P * G * P) = P * G * P * diagonal d := by
    ext i j
    rw [hP]
    simp only [mul_diagonal, diagonal_mul, hp]
    by_cases hi : Complex.normSq (d i) = c
    · by_cases hj : Complex.normSq (d j) = c
      · simp only [hi, hj, ↓reduceIte, one_mul, mul_one]
        by_cases hG0 : G i j = 0
        · rw [hG0, mul_zero, zero_mul]
        · have h1 : star (d i) * d j = c := by
            by_contra h
            exact hG0 (frameGram_eq_zero hA hU₀ i j h)
          rw [eq_of_star_mul_eq hc ((star_mul_self_eq_iff _ _).mpr hi) h1, mul_comm]
      · simp [hi, hj]
    · simp [hi]
  have hDG' : diagonal d * G' = G' * diagonal d := by
    rw [hG', mul_add, add_mul, hDPGP, hDQ]
  have cP : Commute P (R : Matrix (Fin n) (Fin n) ℂ) := hRc P hPG'
  have cD : Commute (diagonal d) (R : Matrix (Fin n) (Fin n) ℂ) := hRc _ hDG'
  refine ⟨U₀ * R, ?_, ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hU₀, mul_assoc, cD.eq, ← mul_assoc]
  · set Rm : Matrix (Fin n) (Fin n) ℂ := (R : Matrix (Fin n) (Fin n) ℂ) with hRm
    have hgram : ((U₀ * R : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        signatureMatrix n r * ((U₀ * R : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
          Matrix (Fin n) (Fin n) ℂ) = Rmᴴ * G * Rm := by
      rw [Units.val_mul, conjTranspose_mul, hG]
      simp only [mul_assoc, hRm]
    have cPh : Commute P Rmᴴ := by
      have h := congrArg conjTranspose cP.eq
      simp only [conjTranspose_mul, hPh] at h
      exact h.symm
    have hPhx : ∀ X : Matrix (Fin n) (Fin n) ℂ, P * (Rmᴴ * X) = Rmᴴ * (P * X) := fun X => by
      rw [← mul_assoc, cPh.eq, mul_assoc]
    have hPGPx : ∀ X : Matrix (Fin n) (Fin n) ℂ, P * (G * (P * X)) = P * (G * X) := fun X => by
      rw [← mul_assoc, ← mul_assoc, ← hPG, mul_assoc]
    have h1 : Rmᴴ * (P * G * P) * Rm = 1 - Rmᴴ * Q * Rm := by
      rw [eq_sub_iff_add_eq, ← hR, hG', mul_add, add_mul]
    have h2 : P * (Rmᴴ * G * Rm) = Rmᴴ * (P * G * P) * Rm := by
      simp only [mul_assoc, hPhx, hPGPx]
    have hPgram : P * (Rmᴴ * G * Rm) = P := by
      calc P * (Rmᴴ * G * Rm) = P * (P * (Rmᴴ * G * Rm)) := by rw [hPPx]
        _ = P * (1 - Rmᴴ * Q * Rm) := by rw [h2, h1]
        _ = P := by simp only [mul_sub, mul_one, mul_assoc, hPhx, hPQx, mul_zero, sub_zero]
    have hXh : (Rmᴴ * G * Rm)ᴴ = Rmᴴ * G * Rm := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hGh, mul_assoc]
    have hgramP : Rmᴴ * G * Rm * P = P := by
      have h := congrArg conjTranspose hPgram
      rwa [conjTranspose_mul, hXh, hPh] at h
    intro i j hij
    rw [hgram]
    rcases hij with hi | hj
    · have h := congrFun (congrFun hPgram i) j
      rw [hP, diagonal_mul, diagonal_apply] at h
      by_cases hij : i = j
      · subst hij
        simpa [hp, hi] using h
      · simpa [hp, hi, hij] using h
    · have h := congrFun (congrFun hgramP i) j
      rw [hP, mul_diagonal, diagonal_apply] at h
      by_cases hij : i = j
      · subst hij
        simpa [hp, hj] using h
      · simpa [hp, hj, hij] using h

/-- **Normalized eigenframes.** A semisimple similitude (with nonzero multiplier `c`) of a
Hermitian form with at most one negative square has an eigenframe, with any prescribed
list of eigenvalues `d` realized by some eigenframe, whose Gram matrix is the normal form
`similitudeFrameGram c d`, provided the form is positive definite or some index is not
self-paired. -/
theorem exists_similitudeFrame (hr : n ≤ r + 1) (hc : c ≠ 0)
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (U₀ : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU₀ : A * (U₀ : Matrix (Fin n) (Fin n) ℂ) = U₀ * diagonal d)
    (hne : n ≤ r ∨ ∃ i, Complex.normSq (d i) ≠ c) :
    ∃ U : (Matrix (Fin n) (Fin n) ℂ)ˣ, A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d ∧
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U = similitudeFrameGram c d := by
  classical
  obtain ⟨U₁, hU₁, hδ⟩ := exists_selfPaired_orthonormal_frame hr hc hA U₀ hU₀ hne
  rcases hne with hnr | ⟨i₀, hi₀⟩
  · refine ⟨U₁, hU₁, ?_⟩
    ext i j
    have hi := normSq_eq_of_definite hnr hA U₁ hU₁ i
    rw [hδ i j (Or.inl hi)]
    simp [similitudeFrameGram, hi]
  · obtain ⟨i₁, h10, hi₁, hβ, -, hS⟩ := exists_hyperbolic_partner hr hc hA U₁ hU₁ hi₀
    set G : Matrix (Fin n) (Fin n) ℂ :=
      (U₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U₁ with hG
    have hGs : star (G i₀ i₁) = G i₁ i₀ :=
      congrFun (congrFun (gram_conjTranspose (r := r) (U₁ : Matrix (Fin n) (Fin n) ℂ)) i₁) i₀
    set e : Fin n → ℂ := fun i => if i = i₁ then (G i₀ i₁)⁻¹ else 1 with he
    have he0 : ∀ i, e i ≠ 0 := by
      intro i
      simp only [he]
      split_ifs
      · exact inv_ne_zero hβ
      · exact one_ne_zero
    have heS : ∀ k, Complex.normSq (d k) = c → e k = 1 := fun k hk => by
      have hk1 : k ≠ i₁ := fun h => hi₁ (h ▸ hk)
      simp only [he]
      exact ite_eq_right hk1
    have e0 : e i₀ = 1 := by
      simp only [he]
      exact ite_eq_right h10.symm
    have e1 : e i₁ = (G i₀ i₁)⁻¹ := by
      simp only [he, ↓reduceIte]
    let E : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      ⟨diagonal e, diagonal fun i => (e i)⁻¹,
        by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
           exact mul_inv_cancel₀ (he0 i),
        by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
           exact inv_mul_cancel₀ (he0 i)⟩
    refine ⟨U₁ * E, ?_, ?_⟩
    · change A * ((U₁ : Matrix (Fin n) (Fin n) ℂ) * diagonal e) = U₁ * diagonal e * diagonal d
      rw [← mul_assoc, hU₁, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      funext i
      exact mul_comm _ _
    · change ((U₁ : Matrix (Fin n) (Fin n) ℂ) * diagonal e)ᴴ * signatureMatrix n r *
        (U₁ * diagonal e) = _
      have hEG : ((U₁ : Matrix (Fin n) (Fin n) ℂ) * diagonal e)ᴴ * signatureMatrix n r *
          (U₁ * diagonal e) = (diagonal e)ᴴ * G * diagonal e := by
        rw [conjTranspose_mul, hG]
        simp only [mul_assoc]
      rw [hEG]
      ext i j
      rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, similitudeFrameGram,
        Matrix.of_apply]
      by_cases hi : Complex.normSq (d i) = c
      · rw [hδ i j (Or.inl hi), heS i hi, ite_eq_left hi]
        by_cases hij : i = j
        · subst hij
          simp [heS i hi]
        · simp [hij]
      · rw [ite_eq_right hi]
        by_cases hj : Complex.normSq (d j) = c
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          rw [hδ i j (Or.inr hj), ite_eq_right hij, ite_eq_left (Or.inl hj), mul_zero, zero_mul]
        · by_cases hij : i = j
          · have hii : G i i = 0 := gram_self_eq_zero hA hU₁ hi
            rw [ite_eq_left (Or.inr hij), ← hij, hii, mul_zero, zero_mul]
          · rw [ite_eq_right (not_or.mpr ⟨hj, hij⟩)]
            have key : (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) := by
              rcases hS i hi with h1 | h1 <;> rcases hS j hj with h2 | h2
              · exact absurd (h1.trans h2.symm) hij
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact absurd (h1.trans h2.symm) hij
            rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, e0, e1, star_one, one_mul, mul_inv_cancel₀ hβ]
            · rw [h1, h2, e0, e1, mul_one, ← hGs, ← star_mul', inv_mul_cancel₀ hβ, star_one]

end FrameMain

section SingleClass

variable {n r : ℕ} {c : ℝ}

/-- A unit preserving the form lies in the signature unitary group. -/
theorem mem_signatureUnitary_of_conjTranspose_mul (k : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hk : (k : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * k = signatureMatrix n r) :
    k ∈ signatureUnitary n r := by
  refine ((signatureAdjoint n r).mem_unitary_iff k).mpr ?_
  rw [signatureAdjoint_eq]
  apply mul_eq_one_comm.mpr
  calc signatureMatrix n r * (k : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * k
      = signatureMatrix n r * ((k : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * k) := by
        simp only [mul_assoc]
    _ = 1 := by rw [hk, signatureMatrix_sq]

/-- Two frames with the same Gram matrix differ by a unit of the signature unitary group. -/
theorem mem_signatureUnitary_of_gram_eq (U V : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (h : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * V =
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) :
    V * U⁻¹ ∈ signatureUnitary n r := by
  apply mem_signatureUnitary_of_conjTranspose_mul
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ) = 1 := U.mul_inv
  calc ((V * U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        signatureMatrix n r * ((V * U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
      = ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * V) *
            ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [Units.val_mul, conjTranspose_mul, mul_assoc]
    _ = ((U : Matrix (Fin n) (Fin n) ℂ) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
          Matrix (Fin n) (Fin n) ℂ))ᴴ * signatureMatrix n r *
          ((U : Matrix (Fin n) (Fin n) ℂ) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
            Matrix (Fin n) (Fin n) ℂ)) := by
        rw [h]
        simp only [conjTranspose_mul, mul_assoc]
    _ = signatureMatrix n r := by rw [hU, conjTranspose_one, one_mul, mul_one]

/-- Conjugating, by a frame with Gram matrix `N`, a unit that preserves `N` gives a unit of
the signature unitary group. -/
theorem conj_mem_signatureUnitary_of_gram (U X : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {N : Matrix (Fin n) (Fin n) ℂ}
    (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U = N)
    (hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * N * X = N) :
    U * X * U⁻¹ ∈ signatureUnitary n r := by
  apply mem_signatureUnitary_of_gram_eq U (U * X)
  rw [Units.val_mul, conjTranspose_mul]
  calc (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r *
        ((U : Matrix (Fin n) (Fin n) ℂ) * X)
      = (X : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U) * X := by
        simp only [mul_assoc]
    _ = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n r * U := by rw [hU, hX]

/-- A diagonal matrix preserves a Gram matrix `N` when its entries satisfy
`conj (w i) * w j = 1` wherever `N` has a nonzero entry. -/
theorem diagonal_conjTranspose_mul_mul_diagonal {N : Matrix (Fin n) (Fin n) ℂ}
    {w : Fin n → ℂ} (hw : ∀ i j, N i j ≠ 0 → star (w i) * w j = 1) :
    (diagonal w)ᴴ * N * diagonal w = N := by
  ext i j
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
  by_cases h : N i j = 0
  · rw [h, mul_zero, zero_mul]
  · calc star (w i) * N i j * w j = N i j * (star (w i) * w j) := by ring
      _ = N i j := by rw [hw i j h, mul_one]

/-- Every root of the characteristic polynomial is an eigenvalue listed by an eigenframe. -/
theorem exists_eq_of_mem_charpoly_roots {A : Matrix (Fin n) (Fin n) ℂ}
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) {d : Fin n → ℂ}
    (hU : A * (U : Matrix (Fin n) (Fin n) ℂ) = U * diagonal d) {z : ℂ}
    (hz : z ∈ A.charpoly.roots) : ∃ i, z = d i := by
  have hdet : IsUnit (U : Matrix (Fin n) (Fin n) ℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  have h := C_det_mul_charpoly_of_mul_eq_mul hU
  have hC : (C (U : Matrix (Fin n) (Fin n) ℂ).det : ℂ[X]) ≠ 0 := C_ne_zero.mpr hdet.ne_zero
  rw [mul_right_inj' hC, charpoly_diagonal] at h
  obtain ⟨-, hz⟩ := mem_roots'.mp hz
  rw [h, IsRoot.def, eval_prod] at hz
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨i, sub_eq_zero.mp ?_⟩
  simpa using hi

/-- **Single class.** Two semisimple similitudes, with the same nonzero multiplier, of a
Hermitian form with at most one negative square, which are conjugate under `GL_n(ℂ)`,
are conjugate under the unitary group of the form, provided the form is positive definite
or some root of the characteristic polynomial is not self-paired. -/
theorem exists_signatureUnitary_semiconj (hr : n ≤ r + 1) (hc : c ≠ 0)
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r)
    (hB : Bᴴ * signatureMatrix n r * B = (c : ℂ) • signatureMatrix n r)
    (hss : Module.End.IsSemisimple A.toLin') (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : SemiconjBy (g : Matrix (Fin n) (Fin n) ℂ) A B)
    (hne : n ≤ r ∨ ∃ z ∈ A.charpoly.roots, Complex.normSq z ≠ c) :
    ∃ k : signatureUnitary n r,
      SemiconjBy ((k : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) A B := by
  obtain ⟨U₀, d, hU₀⟩ := exists_eigenframe_of_isSemisimple A hss
  have hne' : n ≤ r ∨ ∃ i, Complex.normSq (d i) ≠ c := by
    rcases hne with h | ⟨z, hz, hzc⟩
    · exact Or.inl h
    · obtain ⟨i, rfl⟩ := exists_eq_of_mem_charpoly_roots U₀ hU₀ hz
      exact Or.inr ⟨i, hzc⟩
  have hV₀ : B * ((g * U₀ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      ((g * U₀ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * diagonal d := by
    rw [Units.val_mul, ← mul_assoc, ← hg.eq]
    simp only [mul_assoc]
    rw [hU₀]
  obtain ⟨U, hU, hUg⟩ := exists_similitudeFrame hr hc hA U₀ hU₀ hne'
  obtain ⟨V, hV, hVg⟩ := exists_similitudeFrame hr hc hB (g * U₀) hV₀ hne'
  refine ⟨⟨V * U⁻¹, mem_signatureUnitary_of_gram_eq U V (hVg.trans hUg.symm)⟩, ?_⟩
  change (V : Matrix (Fin n) (Fin n) ℂ) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ) * A = B * ((V : Matrix (Fin n) (Fin n) ℂ) *
      ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))
  have hUi : ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * A =
      diagonal d * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    calc ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * A
        = ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
            (A * U) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [mul_assoc, mul_assoc, U.mul_inv, mul_one]
      _ = _ := by rw [hU, ← mul_assoc, U.inv_mul, one_mul]
  calc (V : Matrix (Fin n) (Fin n) ℂ) * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) * A
      = V * (((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * A) :=
        mul_assoc _ _ _
    _ = V * diagonal d * ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
        rw [hUi, mul_assoc]
    _ = _ := by rw [← hV, mul_assoc]

end SingleClass

end Langlands.Shimura
