import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningSphericalWeight
import Langlands.Representation.Archimedean.BanachModerateGrowth
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Heights on lower unipotent translates over `ℝ` and `ℂ`

For a fixed `S ∈ GL_N(F)` and `h = L S` with `L` lower unitriangular, the height
`‖h‖_H = max (1, ‖h‖, ‖h⁻¹‖)` is bounded by a constant multiple of the spherical weight
`φ_f(h)` with `f_p = N (p + 1)`. See the paired Markdown.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean SphericalWeight

set_option backward.isDefEq.respectTransparency false

namespace HeightBound

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Matrix norms and determinants -/

/-- An entry is bounded by the `ℓ∞` operator norm. -/
theorem norm_apply_le_norm (A : Matrix (Fin N) (Fin N) F) (i j : Fin N) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖A i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- A matrix whose entries are bounded by `x` has `ℓ∞` operator norm at most `N x`. -/
theorem norm_le_of_apply_le {A : Matrix (Fin N) (Fin N) F} {x : ℝ} (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) : ‖A‖ ≤ N * x := by
  rw [Matrix.linfty_opNorm_def]
  have h : ∀ i, (∑ j, ‖A i j‖₊ : NNReal) ≤ (N : NNReal) * x.toNNReal := fun i => by
    calc ∑ j, ‖A i j‖₊ ≤ ∑ _j : Fin N, x.toNNReal :=
          Finset.sum_le_sum fun j _ => by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx]
            exact hA i j
      _ = (N : NNReal) * x.toNNReal := by simp
  have h' := Finset.sup_le fun i (_ : i ∈ Finset.univ) => h i
  calc _ ≤ (((N : NNReal) * x.toNNReal : NNReal) : ℝ) := by exact_mod_cast h'
    _ = N * x := by rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal x hx]

/-- Entrywise domination of norms gives domination of `ℓ∞` operator norms. -/
theorem norm_le_norm_of_apply_le {A A' : Matrix (Fin N) (Fin N) F}
    (h : ∀ i j, ‖A i j‖ ≤ ‖A' i j‖) : ‖A‖ ≤ ‖A'‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_mono_fun fun i _ =>
    Finset.sum_le_sum fun j _ => (show ‖A i j‖₊ ≤ ‖A' i j‖₊ from h i j)

/-- Hadamard-free determinant bound: `‖det A‖ ≤ N! x^N` when every entry has norm `≤ x`. -/
theorem norm_det_le {A : Matrix (Fin N) (Fin N) F} {x : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ N.factorial * x ^ N := by
  have h := Matrix.det_le (abv := NormedField.toAbsoluteValue F) (x := x) hA
  simpa [nsmul_eq_mul, Fintype.card_fin] using h

/-- A unitary matrix has `ℓ∞` operator norm at most `N`. -/
theorem norm_unitary_le {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    ‖(k : Matrix (Fin N) (Fin N) F)‖ ≤ N := by
  simpa using norm_le_of_apply_le zero_le_one (entry_norm_bound_of_unitary hk)

/-! ### Padded minors -/

/-- For `T` upper triangular, `padded q (T X) = padded q T * padded q X`. -/
theorem padded_mul {T : Matrix (Fin N) (Fin N) F} (hT : T.IsUpperTriangular) (q : ℕ)
    (X : Matrix (Fin N) (Fin N) F) :
    GramFormula.padded q (T * X) = GramFormula.padded q T * GramFormula.padded q X := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hr : q ≤ (r : ℕ)
  · have hterm : ∀ l, GramFormula.padded q T r l * GramFormula.padded q X l c =
        T r l * (if q ≤ (c : ℕ) then X l c else 0) := by
      intro l
      rw [GramFormula.padded_apply_of_le hT hr]
      by_cases hl : l < r
      · rw [hT hl, zero_mul, zero_mul]
      · have hql : q ≤ (l : ℕ) := le_trans hr (show (r : ℕ) ≤ l from Fin.not_lt.mp hl)
        congr 1
        simp only [GramFormula.padded, Matrix.of_apply]
        by_cases hc : q ≤ (c : ℕ)
        · rw [ite_eq_left ⟨hql, hc⟩, ite_eq_left hc]
        · rw [ite_eq_right fun h => hc h.2, ite_eq_right hc, Matrix.one_apply_ne]
          intro hlc
          subst hlc
          exact hc hql
    simp_rw [hterm]
    simp only [GramFormula.padded, Matrix.of_apply]
    by_cases hc : q ≤ (c : ℕ)
    · rw [ite_eq_left ⟨hr, hc⟩, Matrix.mul_apply]
      simp [hc]
    · rw [ite_eq_right fun h => hc h.2, Matrix.one_apply_ne]
      · simp [hc]
      · intro hrc
        subst hrc
        exact hc hr
  · push Not at hr
    simp only [GramFormula.padded_apply_of_lt T hr, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [GramFormula.padded_apply_of_lt X hr, GramFormula.padded_apply_of_lt (T * X) hr]

/-- For `L` lower unitriangular and `p ≤ q`, the padded matrix of `L` with the columns `p` and
`q` exchanged has determinant `L q p`. -/
theorem det_padded_swap {L : Matrix (Fin N) (Fin N) F} (hL : L.IsLowerTriangular)
    (hL1 : ∀ i, L i i = 1) {p q : Fin N} (hpq : p ≤ q) :
    (GramFormula.padded q (L.submatrix id (Equiv.swap p q))).det = L q p := by
  have hlow : (GramFormula.padded q (L.submatrix id (Equiv.swap p q))).IsLowerTriangular := by
    intro r c hrc
    change r < c at hrc
    simp only [GramFormula.padded, Matrix.of_apply, Matrix.submatrix_apply, id]
    split_ifs with h
    · have hcq : q < c := lt_of_le_of_lt (by exact_mod_cast h.1) hrc
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_of_le_of_lt hpq hcq)) (ne_of_gt hcq)]
      exact hL hrc
    · exact Matrix.one_apply_ne (ne_of_lt hrc)
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  have hdiag : ∀ r, GramFormula.padded q (L.submatrix id (Equiv.swap p q)) r r =
      if r = q then L q p else 1 := by
    intro r
    simp only [GramFormula.padded, Matrix.of_apply, Matrix.submatrix_apply, id]
    rcases lt_trichotomy r q with hrq | rfl | hrq
    · rw [ite_eq_right fun h => absurd h.1 (not_le.mpr (show (r : ℕ) < q from hrq)), ite_eq_right (ne_of_lt hrq),
        Matrix.one_apply_eq]
    · rw [ite_eq_left ⟨le_rfl, le_rfl⟩, ite_eq_left rfl, Equiv.swap_apply_right]
    · rw [ite_eq_left ⟨le_of_lt hrq, le_of_lt hrq⟩, ite_eq_right (ne_of_gt hrq),
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_of_le_of_lt hpq hrq)) (ne_of_gt hrq), hL1]
  simp_rw [hdiag]
  rw [Finset.prod_ite_eq' Finset.univ q (fun _ => L q p)]
  simp

/-- If `L = T X` with `T` upper triangular, `L` lower unitriangular and the entries of `X`
bounded by `M ≥ 1`, then `‖L q p‖ ≤ N! M^N ‖∏_{l ≥ q} T_{ll}‖` for `p ≤ q`. -/
theorem norm_apply_le_diagonalTail {L T X : Matrix (Fin N) (Fin N) F}
    (hT : T.IsUpperTriangular) (hLTX : L = T * X) (hL : L.IsLowerTriangular)
    (hL1 : ∀ i, L i i = 1) {M : ℝ} (hM : 1 ≤ M) (hX : ∀ i j, ‖X i j‖ ≤ M) {p q : Fin N}
    (hpq : p ≤ q) :
    ‖L q p‖ ≤ N.factorial * M ^ N * ‖GramFormula.diagonalTail q T‖ := by
  have h1 : L.submatrix id (Equiv.swap p q) = T * X.submatrix id (Equiv.swap p q) := by
    rw [hLTX]
    ext i j
    simp [Matrix.mul_apply]
  have h2 := det_padded_swap hL hL1 hpq
  rw [h1, padded_mul hT, Matrix.det_mul, GramFormula.det_padded hT] at h2
  rw [← h2, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (norm_det_le fun i j => ?_) (norm_nonneg _)
  simp only [GramFormula.padded, Matrix.of_apply, Matrix.submatrix_apply, id]
  split_ifs
  · exact hX _ _
  · rw [Matrix.one_apply]
    split_ifs <;> simp [hM, zero_le_one.trans hM]

/-! ### The height bound -/

variable (N) in
/-- The exponent `f_p = N (p + 1)` of the spherical weight that dominates the height. -/
def heightExponent : Fin N → ℝ := fun p => (N : ℝ) * ((p : ℕ) + 1 : ℝ)

/-- `∏_r ∏_{l ≥ r} x_l = ∏_l x_l ^ (l + 1)`. -/
theorem prod_prod_ite_le (x : Fin N → ℝ) :
    ∏ r : Fin N, ∏ l : Fin N, (if r ≤ l then x l else 1) = ∏ l : Fin N, x l ^ ((l : ℕ) + 1) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_ge_eq_Iic, Fin.card_Iic]

/-- **Height bound.** For a fixed `S`, the height of `h` with `h S⁻¹` lower unitriangular is at
most a constant multiple of `φ_f(h)`, `f_p = N (p + 1)`. -/
theorem exists_unitHeight_le (S : Langlands.GeneralLinear N F) :
    ∃ C : ℝ, ∀ h : Langlands.GeneralLinear N F, (h * S⁻¹).val.IsLowerTriangular →
      (∀ i, (h * S⁻¹).val i i = 1) →
      unitHeight (A := Matrix (Fin N) (Fin N) F) h ≤
        C * sphericalWeight (heightExponent N) h := by
  set M : ℝ := max 1 ((N : ℝ) * ‖(S⁻¹ : Langlands.GeneralLinear N F).val‖) with hMdef
  have hM : 1 ≤ M := le_max_left _ _
  set C₀ : ℝ := N.factorial * M ^ N with hC₀def
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hfac (one_le_pow₀ hM)
  refine ⟨(1 + N + N * N.factorial) * C₀ ^ (N * N) * unitHeight (A := Matrix (Fin N) (Fin N) F) S,
    fun h hlow hone => ?_⟩
  obtain ⟨a, u, k, hk, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact h
  set L : Matrix (Fin N) (Fin N) F := (Iwasawa.diagonalUnits a * u.val * k * S⁻¹).val with hLdef
  set T : Matrix (Fin N) (Fin N) F := (Iwasawa.diagonalUnits a).val * u.val.val with hTdef
  set X : Matrix (Fin N) (Fin N) F := k.val * (S⁻¹ : Langlands.GeneralLinear N F).val with hXdef
  have hT : T.IsUpperTriangular := (Matrix.blockTriangular_diagonal _).mul u.2.1
  have hTdiag : ∀ l, T l l = a l := fun l => by
    rw [hTdef, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul, u.2.2 l, mul_one]
  have hLTX : L = T * X := by
    simp only [hLdef, hTdef, hXdef, Units.val_mul, Matrix.mul_assoc]
  have hX : ∀ i j, ‖X i j‖ ≤ M := fun i j =>
    (norm_apply_le_norm X i j).trans <| (Matrix.linfty_opNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right (norm_unitary_le hk) (norm_nonneg _)).trans (le_max_right _ _)
  -- the tails `D_r = ‖∏_{l ≥ r} a_l‖`
  set D : Fin N → ℝ := fun r => ‖GramFormula.diagonalTail r T‖ with hDdef
  have hentry : ∀ r c, ‖L r c‖ ≤ C₀ * D r := by
    intro r c
    by_cases hcr : c ≤ r
    · exact norm_apply_le_diagonalTail hT hLTX hlow hone hM hX hcr
    · push Not at hcr
      rw [hlow hcr, norm_zero]
      positivity
  have hD1 : ∀ r, 1 ≤ C₀ * D r := fun r => by
    have := hentry r r
    rwa [hone r, norm_one] at this
  set x : ℝ := ∏ r, C₀ * D r with hxdef
  have hx1 : 1 ≤ x := Finset.one_le_prod₀ fun r _ => hD1 r
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hDx : ∀ r, C₀ * D r ≤ x := fun r => by
    rw [hxdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hD1 r))
      (Finset.one_le_prod₀ fun r' _ => hD1 r')
  have hLx : ∀ r c, ‖L r c‖ ≤ x := fun r c => (hentry r c).trans (hDx r)
  -- the inverse of `L` is its adjugate
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    exact Finset.prod_eq_one fun i _ => hone i
  have hLinv : ((Iwasawa.diagonalUnits a * u.val * k * S⁻¹)⁻¹ :
      Langlands.GeneralLinear N F).val = L.adjugate := by
    rw [Matrix.coe_units_inv, ← hLdef, Matrix.inv_def, hdetL, Ring.inverse_one, one_smul]
  have hadj : ∀ i j, ‖L.adjugate i j‖ ≤ N.factorial * x ^ N := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine norm_det_le fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp [hx1, hx0]
    · exact hLx r c
  have hxN : x ≤ x ^ N ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact Or.inr hN
    · exact Or.inl (le_self_pow₀ hx1 hN.ne')
  have hheightL : unitHeight (A := Matrix (Fin N) (Fin N) F)
      (Iwasawa.diagonalUnits a * u.val * k * S⁻¹) ≤ (1 + N + N * N.factorial) * x ^ N := by
    have hxN1 : 1 ≤ x ^ N := one_le_pow₀ hx1
    have hnormL : ‖L‖ ≤ N * x ^ N := by
      refine (norm_le_of_apply_le hx0 hLx).trans ?_
      rcases hxN with h | h
      · exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      · simp [h]
    have hnormLinv : ‖L.adjugate‖ ≤ N * (N.factorial * x ^ N) :=
      norm_le_of_apply_le (by positivity) hadj
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hNf0 : (0 : ℝ) ≤ N * N.factorial := by positivity
    have hxN0 : 0 ≤ x ^ N := by positivity
    refine max_le ?_ (max_le ?_ ?_)
    · exact one_le_mul_of_one_le_of_one_le (by linarith) hxN1
    · exact hnormL.trans (mul_le_mul_of_nonneg_right (by linarith) hxN0)
    · rw [hLinv]
      refine hnormLinv.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hxN0
  -- `x ^ N = C₀ ^ (N N) φ_f(h)`
  have hP : x ^ N = C₀ ^ (N * N) * sphericalWeight (heightExponent N)
      (Iwasawa.diagonalUnits a * u.val * k) := by
    rw [sphericalWeight_iwasawa _ a u hk, hxdef, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
    congr 1
    have hDr : ∀ r : Fin N, D r = ∏ l : Fin N, (if r ≤ l then ‖(a l : F)‖ else 1) := by
      intro r
      simp only [hDdef, GramFormula.diagonalTail, norm_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs with h1 h2 h2
      · rw [hTdiag]
      · exact absurd (by exact_mod_cast h1) h2
      · exact absurd (by exact_mod_cast h2) h1
      · exact norm_one
    simp_rw [hDr]
    rw [prod_prod_ite_le, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [heightExponent, ← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  calc unitHeight (A := Matrix (Fin N) (Fin N) F) (Iwasawa.diagonalUnits a * u.val * k)
      = unitHeight (A := Matrix (Fin N) (Fin N) F)
          (Iwasawa.diagonalUnits a * u.val * k * S⁻¹ * S) := by rw [inv_mul_cancel_right]
    _ ≤ unitHeight (A := Matrix (Fin N) (Fin N) F) (Iwasawa.diagonalUnits a * u.val * k * S⁻¹) *
          unitHeight (A := Matrix (Fin N) (Fin N) F) S := unitHeight_mul_le _ _
    _ ≤ (1 + N + N * N.factorial) * x ^ N * unitHeight (A := Matrix (Fin N) (Fin N) F) S :=
          mul_le_mul_of_nonneg_right hheightL (zero_le_one.trans (one_le_unitHeight _))
    _ = _ := by rw [hP]; ring

end HeightBound

end Langlands.NormalizedIntertwining.Archimedean
