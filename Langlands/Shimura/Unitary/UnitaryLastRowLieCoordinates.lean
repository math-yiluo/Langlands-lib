import Langlands.Shimura.Unitary.SignatureUnitaryExponential
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Last-row coordinates on the compact unitary Lie algebra

The upper-left skew-Hermitian block gives the stabilizer directions. The
complex off-diagonal row and the imaginary diagonal entry give the directions
visible on the unit sphere.
-/

open Matrix

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {m : ℕ}

local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "K" n:max => skewAdjoint.submodule ℝ (M n)
local notation "V" n:max => skewCommutant (signatureAdjoint n n) (1 : M n)
local notation "Row" => Matrix (Fin 1) (Fin m) ℂ
local notation "Full" => Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℂ
local notation "E" => Matrix.reindexAlgEquiv ℝ ℂ (finSumFinEquiv (m := m) (n := 1))

private def imaginaryCorner (t : ℝ) : M 1 := Matrix.of fun _ _ => (t : ℂ) * Complex.I

private theorem skew_imaginaryCorner (t : ℝ) :
    (imaginaryCorner t)ᴴ = -imaginaryCorner t := by
  ext i j
  apply Complex.ext <;> simp [imaginaryCorner, conjTranspose_apply, Complex.mul_re, Complex.mul_im]

private theorem split_skew_iff (A : M m) (B : Matrix (Fin m) (Fin 1) ℂ)
    (C : Row) (D : M 1) :
    E (fromBlocks A B C D) ∈ V (m + 1) ↔ Aᴴ = -A ∧ B = -Cᴴ ∧ Dᴴ = -D := by
  change (signatureAdjoint (m + 1) (m + 1) (E (fromBlocks A B C D)) =
    -E (fromBlocks A B C D) ∧ Commute _ 1) ↔ _
  simp only [signatureAdjoint_self_apply, star_eq_conjTranspose, Commute.one_right, and_true]
  rw [show (E (fromBlocks A B C D))ᴴ = E ((fromBlocks A B C D)ᴴ) from rfl,
    ← map_neg, (E).injective.eq_iff, fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_inj]
  constructor
  · rintro ⟨hA, hB, _, hD⟩
    exact ⟨hA, neg_eq_iff_eq_neg.mp hB.symm, hD⟩
  · rintro ⟨hA, rfl, hD⟩
    simp [hA, hD]

/-- Assemble a skew-Hermitian matrix from its upper-left block, complex last
row entries and real last diagonal parameter. -/
def unitaryLastRowLieCoordinates : (↥(K m) × (Row × ℝ)) ≃ₗ[ℝ] ↥(V (m + 1)) := by
  let F : (↥(K m) × (Row × ℝ)) →ₗ[ℝ] Full :=
    { toFun := fun x => fromBlocks x.1.val (-x.2.1ᴴ) x.2.1 (imaginaryCorner x.2.2)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, conjTranspose_add, neg_add]
        rw [fromBlocks_add]
        congr 1
        ext i j
        simp [imaginaryCorner, add_mul]
      map_smul' := by
        intro a x
        change fromBlocks (a • x.1.val) (-(a • x.2.1)ᴴ) (a • x.2.1)
          (imaginaryCorner (a * x.2.2)) = a • fromBlocks x.1.val (-x.2.1ᴴ) x.2.1
            (imaginaryCorner x.2.2)
        rw [fromBlocks_smul, conjTranspose_smul, star_trivial, smul_neg]
        congr 1
        ext i j
        simp [imaginaryCorner, Complex.real_smul, Complex.ofReal_mul, mul_assoc] }
  let L : (↥(K m) × (Row × ℝ)) →ₗ[ℝ] ↥(V (m + 1)) :=
    ((E).toLinearMap.comp F).codRestrict _ fun x =>
      (split_skew_iff _ _ _ _).mpr ⟨x.1.property, rfl, skew_imaginaryCorner x.2.2⟩
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · rintro ⟨A, B, t⟩ ⟨A', B', t'⟩ heq
    have h := (E).injective (congrArg Subtype.val heq)
    change fromBlocks A.val (-Bᴴ) B (imaginaryCorner t) =
      fromBlocks A'.val (-B'ᴴ) B' (imaginaryCorner t') at h
    rcases fromBlocks_inj.mp h with ⟨hA, _, hB, ht⟩
    refine Prod.ext (Subtype.ext hA) (Prod.ext hB ?_)
    simpa [imaginaryCorner, Complex.mul_im] using congrArg (fun D : M 1 => (D 0 0).im) ht
  · intro X
    let Y : Full := (E).symm X.val
    have hY : E (fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂) = X.val := by
      rw [fromBlocks_toBlocks, show Y = (E).symm X.val from rfl, AlgEquiv.apply_symm_apply]
    have hmem : E (fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂) ∈ V (m + 1) :=
      hY ▸ X.property
    obtain ⟨hA, hB, hD⟩ := (split_skew_iff _ _ _ _).mp hmem
    let d := Y.toBlocks₂₂ 0 0
    have hd := congrArg (fun D : M 1 => (D 0 0).re) hD
    have hre : d.re = 0 := by
      change (star d).re = (-d).re at hd
      simp at hd
      linarith
    have ht : imaginaryCorner d.im = Y.toBlocks₂₂ := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      apply Complex.ext
      · simpa [imaginaryCorner, Complex.mul_re, d] using hre.symm
      · simp [imaginaryCorner, Complex.mul_im, d]
    refine ⟨(⟨Y.toBlocks₁₁, hA⟩, Y.toBlocks₂₁, d.im), Subtype.ext ?_⟩
    change E (fromBlocks Y.toBlocks₁₁ (-Y.toBlocks₂₁ᴴ) Y.toBlocks₂₁ (imaginaryCorner d.im)) =
      X.val
    rwa [ht, ← hB]

@[simp]
theorem unitaryLastRowLieCoordinates_apply (A : K m) (z : Row) (t : ℝ) :
    (unitaryLastRowLieCoordinates (A, z, t) : M (m + 1)) =
      E (fromBlocks A.val (-zᴴ) z (Matrix.of fun _ _ => (t : ℂ) * Complex.I)) := rfl

private theorem trace_lastRowReindex (X : Full) : trace (E X) = trace X :=
  Fintype.sum_equiv (finSumFinEquiv (m := m) (n := 1)).symm _ _ fun _ => rfl

/-- The horizontal trace form has weights \(-2\) on the real and imaginary
parts of the off-diagonal entries and weight \(-1\) on the last diagonal
parameter. -/
theorem re_trace_unitaryLastRowLieCoordinates_mul
    (A A' : K m) (z w : Row) (s t : ℝ) :
    (trace ((unitaryLastRowLieCoordinates (A, z, s) : M (m + 1)) *
      (unitaryLastRowLieCoordinates (A', w, t) : M (m + 1)))).re =
      (trace (A.val * A'.val)).re -
        2 * ∑ i : Fin m, ((z 0 i).re * (w 0 i).re + (z 0 i).im * (w 0 i).im) - s * t := by
  rw [unitaryLastRowLieCoordinates_apply, unitaryLastRowLieCoordinates_apply,
    ← map_mul, trace_lastRowReindex, fromBlocks_multiply]
  simp only [trace, diag, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
    Matrix.add_apply, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.neg_apply,
    conjTranspose_apply, Fin.sum_univ_one, Matrix.of_apply, Complex.add_re,
    Complex.re_sum, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  simp only [mul_zero, sub_zero, mul_one, neg_mul, mul_neg, neg_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

/-- Indices for the real and imaginary parts of the complex row, and the
imaginary diagonal entry. -/
abbrev UnitaryLastRowIndex (m : ℕ) := (Fin 1 × Fin m × Fin 2) ⊕ Fin 1

local notation "Q" => Fin 1 × Fin m × Fin 2
local notation "bQ" => Complex.basisOneI.matrix (Fin 1) (Fin m)

/-- Real coordinate basis of the last-row directions. -/
def unitaryLastRowBasis (m : ℕ) :
    Module.Basis (UnitaryLastRowIndex m) ℝ (Matrix (Fin 1) (Fin m) ℂ × ℝ) :=
  (Complex.basisOneI.matrix (Fin 1) (Fin m)).prod (Module.Basis.singleton (Fin 1) ℝ)

private theorem lastRow_basis_pair (i j : Q) :
    ∑ a : Fin m, (((bQ i) 0 a).re * ((bQ j) 0 a).re +
      ((bQ i) 0 a).im * ((bQ j) 0 a).im) = if i = j then 1 else 0 := by
  obtain ⟨r, a, k⟩ := i
  obtain ⟨s, b, l⟩ := j
  have hr : r = 0 := Subsingleton.elim _ _
  have hs : s = 0 := Subsingleton.elim _ _
  subst r
  subst s
  simp only [Module.Basis.matrix_apply]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.single_apply_same]
    by_cases hab : a = b
    · subst b
      rw [Matrix.single_apply_same]
      fin_cases k <;> fin_cases l <;> simp [Complex.coe_basisOneI]
    · simp [hab, Ne.symm hab]
  · intro j _ hj
    simp [Matrix.single_apply, Ne.symm hj]
  · simp

variable {ι : Type*}

/-- The stabilizer basis followed by the last-row coordinate basis. -/
def unitaryLastRowLieBasis (b : Module.Basis ι ℝ (K m)) :
    Module.Basis (ι ⊕ UnitaryLastRowIndex m) ℝ (V (m + 1)) :=
  (b.prod (unitaryLastRowBasis m)).map (unitaryLastRowLieCoordinates (m := m))

variable [Fintype ι] [DecidableEq ι]

local notation "B" n:max => LinearMap.BilinForm.restrict (matrixRealTraceForm n) (K n)
local notation "BV" n:max => LinearMap.BilinForm.restrict (matrixRealTraceForm n) (V n)

private def lastRowTraceWeight : UnitaryLastRowIndex m → ℝ
  | Sum.inl _ => -2
  | Sum.inr _ => -1

private theorem lastRow_trace_gram (b : Module.Basis ι ℝ (K m)) :
    LinearMap.BilinForm.toMatrix (unitaryLastRowLieBasis b) (BV (m + 1)) =
      fromBlocks (LinearMap.BilinForm.toMatrix b (B m)) 0 0
        (diagonal (lastRowTraceWeight (m := m))) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply,
      matrixRealTraceForm_apply, unitaryLastRowLieBasis, Module.Basis.map_apply, unitaryLastRowBasis,
      Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, Module.Basis.singleton_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, show (0 : Row × ℝ) = (0, 0) from rfl]
  all_goals rw [re_trace_unitaryLastRowLieCoordinates_mul]
  all_goals simp [lastRow_basis_pair, diagonal_apply, lastRowTraceWeight, mul_ite]
  · by_cases h : i = j <;> simp [h]
  · exact Subsingleton.elim _ _

/-- The compact trace volume in last-row coordinates is the trace volume of
the upper-left block multiplied by \(2^m\). -/
theorem sqrt_abs_det_unitaryLastRowTraceGram (b : Module.Basis ι ℝ (K m)) :
    Real.sqrt |(LinearMap.BilinForm.toMatrix (unitaryLastRowLieBasis b) (BV (m + 1))).det| =
      (2 : ℝ) ^ m * Real.sqrt |(LinearMap.BilinForm.toMatrix b (B m)).det| := by
  have hcard : Fintype.card Q = m * 2 := by simp
  rw [lastRow_trace_gram, det_fromBlocks_zero₂₁, abs_mul,
    det_diagonal, Finset.abs_prod, Fintype.prod_sum_type,
    Real.sqrt_mul (abs_nonneg _)]
  simp only [lastRowTraceWeight, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one,
    Finset.prod_const, Finset.card_univ, hcard, one_pow, mul_one, pow_mul]
  rw [Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)]
  ring

end

end Langlands.Shimura
