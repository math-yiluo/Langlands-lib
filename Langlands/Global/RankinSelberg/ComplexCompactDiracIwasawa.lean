import Langlands.Global.RankinSelberg.ComplexCompactDiracCorner
import Langlands.Global.RankinSelberg.RealCompactDiracIwasawa
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension

/-! # Bounds for the complex Iwasawa extension on the lower-unipotent cell -/

noncomputable section

open Finset Matrix Filter Topology
open scoped ComplexConjugate ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.Archimedean.MatrixMinor Langlands.GeneralLinear
open ComplexGramFormula
open ComplexPrincipalSeriesExtension (extension phaseOrth phaseOrthPart phaseOrth_mul
  val_iwasawa gram_conj_eq_ofReal contDiffOn_gramExpression)
open LowerUnipotentRestriction (IsLowerUnipotent)
open RealCompactDirac (growthExponent rpow_le_of_le_of_inv_le tail)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "G" => Langlands.GeneralLinear n ℂ

/-- The scalar Gram factor of the extension in matrix coordinates. -/
def gramMultiplier (s : Fin n → ℂ) (X : Mat) : ℂ :=
  gramExpression s 1 X (X.map (starRingEnd ℂ))

private theorem gram_conj_eq_corner (g : G) (l : ℕ) :
    gram l (g : Mat) ((g : Mat).map (starRingEnd ℂ)) =
      corner ((g : Mat) * (g : Mat)ᴴ) l := by
  obtain ⟨a, u, k, hk, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  let b : Mat := Matrix.diagonal (fun i => (a i : ℂ)) * ((u : G) : Mat)
  have hb : b.IsUpperTriangular := isUpperTriangular_diagonal_mul a u
  have hbk : (↑((Iwasawa.diagonalUnits a : G) * (u : G) * k) : Mat) = b * (k : Mat) :=
    val_iwasawa a u k
  have hk' : (k : Mat) * (k : Mat)ᴴ = 1 := Unitary.mul_star_self_of_mem hk
  have hprod : (b * (k : Mat)) * (b * (k : Mat))ᴴ = b * bᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (k : Mat), hk',
      Matrix.one_mul]
  have hcorner : corner b l = ∏ i ∈ tail n l, b i i := by
    simpa only [Matrix.mul_one, corner_one, mul_one] using corner_upper_mul hb (1 : Mat) l
  have hconj : corner bᴴ l = conj (corner b l) := by
    change corner (b.map (starRingEnd ℂ)).transpose l = _
    rw [corner, minor_transpose, minor_map, ← corner]
  have htail : GramFormula.diagonalTail l b = ∏ i ∈ tail n l, b i i := by
    simp only [GramFormula.diagonalTail, RealCompactDirac.tail, Finset.prod_filter]
  rw [hbk, gram_mul_conj hb (mul_conj_transpose_eq_one_of_mem hk), hprod, corner_upper_mul hb,
    hconj, hcorner, ← htail, self_mul_conj_eq]

private theorem one_le_gram_conj_re (g : G) (hg : IsLowerUnipotent (g : Mat)) (l : ℕ) :
    1 ≤ (gram l (g : Mat) ((g : Mat).map (starRingEnd ℂ))).re := by
  let A := tail n l
  have hsum : gram l (g : Mat) ((g : Mat).map (starRingEnd ℂ)) =
      ((∑ C ∈ powersetCard A.card (univ : Finset (Fin n)), ‖minor (g : Mat) A C‖ ^ 2 : ℝ) : ℂ) := by
    rw [gram_conj_eq_corner, corner, minor_mul _ _ rfl rfl, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hconj : (g : Mat)ᴴ = ((g : Mat).map (starRingEnd ℂ)).transpose := rfl
    rw [hconj, minor_transpose, minor_map, Complex.ofReal_pow]
    exact Complex.mul_conj' _
  rw [hsum, Complex.ofReal_re]
  have hA : A ∈ powersetCard A.card (univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩
  calc
    (1 : ℝ) = ‖minor (g : Mat) A A‖ ^ 2 := by
      rw [← corner, corner_of_isLowerUnipotent hg, norm_one, one_pow]
    _ ≤ _ := Finset.single_le_sum (f := fun C => ‖minor (g : Mat) A C‖ ^ 2)
      (fun _ _ => sq_nonneg _) hA

private theorem norm_entry_le (X : Mat) (i j : Fin n) : ‖X i j‖ ≤ ‖X‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hsum : ‖X i j‖₊ ≤ ∑ k, ‖X i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖X i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hsup : ∑ k, ‖X i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖X i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖X i k‖₊) (Finset.mem_univ i)
  exact_mod_cast hsum.trans hsup

private def gramConstant (n : ℕ) : ℝ := n.factorial * ((n : ℝ) + 1) ^ n

private theorem gramConstant_pos (n : ℕ) : 0 < gramConstant n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold gramConstant
  positivity

private theorem gram_conj_re_le (X : Mat) (l : ℕ) :
    (gram l X (X.map (starRingEnd ℂ))).re ≤ gramConstant n * (1 + ‖X - 1‖) ^ (2 * n) := by
  let z := 1 + ‖X - 1‖
  have hz : 1 ≤ z := le_add_of_nonneg_right (norm_nonneg _)
  have hone (i j : Fin n) : ‖(1 : Mat) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hent (i j : Fin n) : ‖X i j‖ ≤ z := by
    calc
      ‖X i j‖ = ‖(X - 1) i j + (1 : Mat) i j‖ := by rw [Matrix.sub_apply, sub_add_cancel]
      _ ≤ ‖(X - 1) i j‖ + ‖(1 : Mat) i j‖ := norm_add_le _ _
      _ ≤ ‖X - 1‖ + 1 := add_le_add (norm_entry_le _ _ _) (hone i j)
      _ = z := add_comm _ _
  have hGram (i j : Fin n) : ‖paddedGram l X (X.map (starRingEnd ℂ)) i j‖ ≤
      ((n : ℝ) + 1) * z ^ 2 := by
    rw [paddedGram, Matrix.of_apply]
    split_ifs
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
      calc
        ‖∑ k, X i k * starRingEnd ℂ (X j k)‖ ≤ ∑ k, ‖X i k * starRingEnd ℂ (X j k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, z ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_conj, pow_two]
          exact mul_le_mul (hent i k) (hent j k) (norm_nonneg _) (by positivity)
        _ ≤ ((n : ℝ) + 1) * z ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
          linarith
    · refine (hone i j).trans ?_
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
        (one_le_pow₀ hz)
  have hdet := Matrix.det_le (A := paddedGram l X (X.map (starRingEnd ℂ)))
    (abv := NormedField.toAbsoluteValue ℂ) hGram
  simp only [NormedField.toAbsoluteValue_apply, Fintype.card_fin, nsmul_eq_mul] at hdet
  calc
    _ ≤ ‖gram l X (X.map (starRingEnd ℂ))‖ := Complex.re_le_norm _
    _ ≤ n.factorial * (((n : ℝ) + 1) * z ^ 2) ^ n := hdet
    _ = _ := by rw [mul_pow, ← pow_mul, gramConstant, mul_assoc]

/-- Polynomial growth of the scalar multiplier on lower-unipotent matrices. -/
theorem exists_norm_gramMultiplier_le (s : Fin n → ℂ) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, IsLowerUnipotent (g : Mat) →
      ‖gramMultiplier s (g : Mat)‖ ≤ C * (1 + ‖(g : Mat) - 1‖) ^ p := by
  let q := 2 * growthExponent s
  refine ⟨⌈(2 * (n : ℝ)) * q⌉₊, gramConstant n ^ q,
    Real.rpow_nonneg (gramConstant_pos n).le _, fun g hg => ?_⟩
  let X : Mat := g
  let z := 1 + ‖X - 1‖
  let B := gramConstant n * z ^ (2 * n)
  have hz : 1 ≤ z := le_add_of_nonneg_right (norm_nonneg _)
  have hB : 1 ≤ B := (one_le_gram_conj_re g hg 0).trans (gram_conj_re_le X 0)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hpow (l : ℕ) (c : ℂ) :
      ‖gram l X (X.map (starRingEnd ℂ)) ^ c‖ ≤ B ^ |c.re| := by
    have hl := one_le_gram_conj_re g hg l
    have hpos := zero_lt_one.trans_le hl
    rw [(gram_conj_eq_ofReal g.isUnit l).1, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact rpow_le_of_le_of_inv_le hpos (gram_conj_re_le X l) ((inv_le_one_of_one_le₀ hl).trans hB)
  have hmult : ‖gramMultiplier s X‖ ≤ B ^ q := by
    rw [gramMultiplier, gramExpression, map_one, mul_one, norm_prod]
    calc
      _ ≤ ∏ i : Fin n, B ^ |(s i).re| * B ^ |(s i).re| := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_mul]
        refine mul_le_mul (hpow i (s i)) ?_ (norm_nonneg _) (Real.rpow_nonneg hBpos.le _)
        simpa only [Complex.neg_re, abs_neg] using hpow ((i : ℕ) + 1) (-s i)
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hBpos, ← Real.rpow_add hBpos]
        exact congrArg (fun x : ℝ => B ^ x) (two_mul _).symm
  calc
    ‖gramMultiplier s X‖ ≤ B ^ q := hmult
    _ = gramConstant n ^ q * z ^ ((2 * (n : ℝ)) * q) := by
      dsimp only [B]
      rw [Real.mul_rpow (gramConstant_pos n).le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      push_cast
      rfl
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (gramConstant_pos n).le _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz (Nat.le_ceil _)

private theorem gramMultiplier_one (s : Fin n → ℂ) : gramMultiplier s (1 : Mat) = 1 := by
  have h (l : ℕ) : gram l (1 : Mat) ((1 : Mat).map (starRingEnd ℂ)) = 1 := by
    simpa only [Units.val_one, Matrix.conjTranspose_one, mul_one, corner_one] using
      gram_conj_eq_corner (1 : G) l
  simp only [gramMultiplier, gramExpression, h, Complex.one_cpow, one_mul, Finset.prod_const_one,
    map_one]

private theorem phaseOrth_one : phaseOrth (1 : Mat) = 1 := by
  have h := phaseOrth_mul (b := (1 : Mat)) (κ := 1) Matrix.blockTriangular_one
    (fun i => by simp) (by simp)
  simpa only [mul_one, Matrix.one_apply_eq, norm_one, Complex.ofReal_one, div_one,
    Matrix.diagonal_one] using h

private theorem contDiffAt_gramMultiplier (s : Fin n → ℂ) :
    ContDiffAt ℝ 1 (gramMultiplier s) (1 : Mat) :=
  ((contDiffOn_gramExpression s 1).contDiffAt
    (isOpen_setOf_isUnit_matrix.mem_nhds isUnit_one)).of_le (by simp)

private theorem contDiffAt_phaseOrth : ContDiffAt ℝ 1 phaseOrth (1 : Mat) := by
  let e : Mat ≃L[ℝ] (Fin n → Fin n → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  apply (e.comp_contDiffAt_iff).mp
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  let P := MvPolynomial.X (R := ℂ) (Sum.inl (α := Fin n × Fin n) (β := Fin n × Fin n) (i, j))
  have h : ContDiffAt ℝ 1
      (fun X : Mat => gramExpression 0 P X (X.map (starRingEnd ℂ))) 1 :=
    ((contDiffOn_gramExpression 0 P).contDiffAt
      (isOpen_setOf_isUnit_matrix.mem_nhds isUnit_one)).of_le (by simp)
  change ContDiffAt ℝ 1 (fun X : Mat => hatCoord i j X (X.map (starRingEnd ℂ))) 1
  simpa only [P, gramExpression, Pi.zero_apply, neg_zero, Complex.cpow_zero, one_mul,
    Finset.prod_const_one, MvPolynomial.eval_X, Sum.elim_inl] using h

private theorem exists_local_extension_bounds (s : Fin n → ℂ) :
    ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ X : Mat, ‖X - 1‖ < ε →
      ‖gramMultiplier s X - 1‖ ≤ B * ‖X - 1‖ ∧ ‖phaseOrth X - 1‖ ≤ B * ‖X - 1‖ := by
  let f : Mat → ℂ × Mat := fun X => (gramMultiplier s X, phaseOrth X)
  have hf : ContDiffAt ℝ 1 f 1 := (contDiffAt_gramMultiplier s).prodMk contDiffAt_phaseOrth
  obtain ⟨B, t, ht, hB⟩ := hf.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨B, ε, B.coe_nonneg, hε, fun X hX => ?_⟩
  have hdist : ‖f X - f 1‖ ≤ (B : ℝ) * ‖X - 1‖ := by
    simpa only [dist_eq_norm] using hB.dist_le_mul X
      (hball (y := X) (by rwa [dist_eq_norm])) 1 (mem_of_mem_nhds ht)
  obtain ⟨hm, hk⟩ := norm_prod_le_iff.mp hdist
  change ‖gramMultiplier s X - gramMultiplier s 1‖ ≤ _ at hm
  change ‖phaseOrth X - phaseOrth 1‖ ≤ _ at hk
  rw [gramMultiplier_one] at hm
  rw [phaseOrth_one] at hk
  exact ⟨hm, hk⟩

/-- Variation of an Iwasawa extension on the lower-unipotent cell, with uniform constants
for compact profiles bounded in supremum norm and Lipschitz seminorm. -/
theorem exists_norm_extension_sub_one_le (s : Fin n → ℂ) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : C(U, ℂ)) (L : ℝ), 0 ≤ L →
      (∀ a b : U, ‖ψ a - ψ b‖ ≤ L * ‖a.val - b.val‖) →
      ∀ g : G, IsLowerUnipotent (g : Mat) →
        ‖extension s ψ g - ψ 1‖ ≤ C * (‖ψ‖ + L) * ‖(g : Mat) - 1‖ *
          (1 + ‖(g : Mat) - 1‖) ^ p := by
  obtain ⟨p, A, hA, hgrowth⟩ := exists_norm_gramMultiplier_le s
  obtain ⟨B, ε, hB, hε, hlocal⟩ := exists_local_extension_bounds s
  let C := B + (A + 1) / ε
  have hBC : B ≤ C := le_add_of_nonneg_right (by positivity)
  have hC : 0 ≤ C := hB.trans hBC
  refine ⟨p, C, hC, fun ψ L hL hLip g hg => ?_⟩
  let y := ‖(g : Mat) - 1‖
  let z := (1 + y) ^ p
  let m := gramMultiplier s (g : Mat)
  let k := phaseOrthPart g
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 1 ≤ z := one_le_pow₀ (le_add_of_nonneg_right hy)
  have hψ := ψ.norm_coe_le_norm k
  change ‖m * ψ k - ψ 1‖ ≤ C * (‖ψ‖ + L) * y * z
  by_cases h : y < ε
  · obtain ⟨hm, hk⟩ := hlocal (g : Mat) h
    change ‖m - 1‖ ≤ B * y at hm
    have hψk : ‖ψ k - ψ 1‖ ≤ L * (B * y) :=
      (hLip k 1).trans (mul_le_mul_of_nonneg_left hk hL)
    rw [show m * ψ k - ψ 1 = (m - 1) * ψ k + (ψ k - ψ 1) by ring]
    calc
      _ ≤ ‖m - 1‖ * ‖ψ k‖ + ‖ψ k - ψ 1‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (B * y) * ‖ψ‖ + L * (B * y) :=
        add_le_add (mul_le_mul hm hψ (norm_nonneg _) (by positivity)) hψk
      _ = B * (‖ψ‖ + L) * y * 1 := by ring
      _ ≤ _ := by gcongr
  · have hεy : ε ≤ y := le_of_not_gt h
    have hAC : (A + 1) / ε ≤ C := le_add_of_nonneg_left hB
    calc
      _ ≤ ‖m‖ * ‖ψ k‖ + ‖ψ 1‖ := by rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ (A * z) * ‖ψ‖ + ‖ψ‖ :=
        add_le_add (mul_le_mul (hgrowth g hg) hψ (norm_nonneg _) (by positivity))
          (ψ.norm_coe_le_norm 1)
      _ ≤ (A * z) * ‖ψ‖ + z * ‖ψ‖ := by
        exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg ψ) hz)
      _ = ((A + 1) / ε) * ‖ψ‖ * ε * z := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hL

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
