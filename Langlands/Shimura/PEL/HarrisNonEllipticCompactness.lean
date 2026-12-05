import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # Compactness along the non-elliptic deformation -/

noncomputable section

open Algebra NumberField Matrix Polynomial Filter Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct Matrix.Norms.Operator NNReal Pointwise

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

section Matrices

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem norm_entry_le_one_of_gram_column {X N : M} {c : ℝ} (hc : |c| = 1)
    (hX : Xᴴ * N * X = (c : ℂ) • N) (i j : Fin n) (hdiag : N j j = 1)
    (hcol : ∀ k, (N * X) k j = X k j) : ‖X i j‖ ≤ 1 := by
  have he : star (fun k => X k j) ⬝ᵥ (fun k => X k j) = (c : ℂ) := by
    calc
      _ = (Xᴴ * (N * X)) j j := by
        rw [Matrix.mul_apply]
        simp only [dotProduct, Pi.star_apply, conjTranspose_apply, hcol]
      _ = _ := by
        rw [← mul_assoc, hX, Matrix.smul_apply, hdiag, smul_eq_mul, mul_one]
  have hsum : ∑ k, Complex.normSq (X k j) = c := by
    simpa only [re_star_dotProduct_self, Complex.ofReal_re] using congrArg Complex.re he
  have h := Finset.single_le_sum (f := fun k => Complex.normSq (X k j))
    (fun k _ => Complex.normSq_nonneg (X k j)) (Finset.mem_univ i)
  rw [hsum, Complex.normSq_eq_norm_sq] at h
  have hc' := (le_abs_self c).trans_eq hc
  nlinarith [norm_nonneg (X i j)]

private theorem gram_hyperbolic_apply {c : ℝ} {d : Fin n → ℂ} {i₀ i₁ : Fin n}
    (h10 : i₁ ≠ i₀) (h₀ : Complex.normSq (d i₀) ≠ c) (h₁ : Complex.normSq (d i₁) ≠ c)
    (hS : ∀ k, Complex.normSq (d k) ≠ c → k = i₀ ∨ k = i₁) (i j : Fin n) :
    similitudeFrameGram c d i j = if Equiv.swap i₀ i₁ i = j then 1 else 0 := by
  by_cases hi₀ : i = i₀
  · subst i
    by_cases hj₁ : j = i₁
    · subst j
      simp [similitudeFrameGram, h₀, h₁, h10.symm]
    · by_cases hj₀ : j = i₀
      · subst j
        simp [similitudeFrameGram, h₀, h10]
      · have hj : Complex.normSq (d j) = c := by
          by_contra h
          exact (hS j h).elim hj₀ hj₁
        simp [similitudeFrameGram, h₀, hj, Ne.symm hj₁]
  · by_cases hi₁ : i = i₁
    · subst i
      by_cases hj₀ : j = i₀
      · subst j
        simp [similitudeFrameGram, h₀, h₁, h10]
      · by_cases hj₁ : j = i₁
        · subst j
          simp [similitudeFrameGram, h₁, h10.symm]
        · have hj : Complex.normSq (d j) = c := by
            by_contra h
            exact (hS j h).elim hj₀ hj₁
          simp [similitudeFrameGram, h₁, hj, Ne.symm hj₀]
    · have hi : Complex.normSq (d i) = c := by
        by_contra h
        exact (hS i h).elim hi₀ hi₁
      simp [similitudeFrameGram, hi, Equiv.swap_apply_of_ne_of_ne hi₀ hi₁]

private theorem mul_gram_hyperbolic_row {N : M} {i₀ i₁ : Fin n}
    (hN : ∀ i j, N i j = if Equiv.swap i₀ i₁ i = j then 1 else 0)
    (X : M) (i j : Fin n) : (N * X) i j = X (Equiv.swap i₀ i₁ i) j := by
  simp [Matrix.mul_apply, hN, ite_mul, eq_comm]

private theorem gram_hyperbolic_pair_value {X N : M} {c : ℝ} {i₀ i₁ : Fin n}
    (hN : ∀ i j, N i j = if Equiv.swap i₀ i₁ i = j then 1 else 0)
    (hX : Xᴴ * N * X = (c : ℂ) • N) (h₀ : ∀ k, k ≠ i₀ → X k i₀ = 0) :
    star (X i₀ i₀) * X i₁ i₁ = c := by
  have he : (Xᴴ * (N * X)) i₀ i₁ = (c : ℂ) := by
    rw [← mul_assoc, hX, Matrix.smul_apply, hN, Equiv.swap_apply_left, ite_eq_left rfl,
      smul_eq_mul, mul_one]
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀] at he
  · simpa only [conjTranspose_apply, mul_gram_hyperbolic_row hN, Equiv.swap_apply_left] using he
  · intro k _ hk
    simp [conjTranspose_apply, h₀ k hk]
  · simp

private theorem norm_entry_le_one_of_hyperbolic_gram {X N : M} {c : ℝ} {i₀ i₁ : Fin n}
    (hc : |c| = 1) (hN : ∀ i j, N i j = if Equiv.swap i₀ i₁ i = j then 1 else 0)
    (hX : Xᴴ * N * X = (c : ℂ) • N) (hα : ‖X i₀ i₀‖ = 1)
    (h₀ : ∀ k, k ≠ i₀ → X k i₀ = 0) (h₁ : ∀ k, k ≠ i₁ → X k i₁ = 0)
    (hr : ∀ j, j ≠ i₀ → j ≠ i₁ → X i₀ j = 0 ∧ X i₁ j = 0) (i j : Fin n) :
    ‖X i j‖ ≤ 1 := by
  by_cases hj₀ : j = i₀
  · subst j
    by_cases hi : i = i₀
    · subst i
      exact hα.le
    · simp [h₀ i hi]
  · by_cases hj₁ : j = i₁
    · subst j
      by_cases hi : i = i₁
      · subst i
        have he := congrArg norm (gram_hyperbolic_pair_value hN hX h₀)
        rw [norm_mul, norm_star, hα, one_mul, Complex.norm_real, Real.norm_eq_abs, hc] at he
        exact he.le
      · simp [h₁ i hi]
    · refine norm_entry_le_one_of_gram_column hc hX i j ?_ ?_
      · rw [hN, Equiv.swap_apply_of_ne_of_ne hj₀ hj₁, ite_eq_left rfl]
      · intro k
        rw [mul_gram_hyperbolic_row hN]
        by_cases hk₀ : k = i₀
        · subst k
          rw [Equiv.swap_apply_left, (hr j hj₀ hj₁).1, (hr j hj₀ hj₁).2]
        · by_cases hk₁ : k = i₁
          · subst k
            rw [Equiv.swap_apply_right, (hr j hj₀ hj₁).1, (hr j hj₀ hj₁).2]
          · rw [Equiv.swap_apply_of_ne_of_ne hk₀ hk₁]

private theorem opNorm_le_of_entries {X : M} (h : ∀ i j, ‖X i j‖ ≤ 1) : ‖X‖ ≤ n := by
  rw [linfty_opNorm_def]
  change ((↑(Finset.univ.sup fun i => ∑ j, ‖X i j‖₊) : ℝ) ≤ ((n : ℝ≥0) : ℝ))
  apply NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)
  calc
    ∑ j, ‖X i j‖₊ ≤ ∑ _j : Fin n, (1 : ℝ≥0) :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (h i j)
    _ = n := by simp

end Matrices

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

namespace NonEllipticFrame

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => pointMatrices D C
local notation "c" => fun γ => ((multiplier σ γ : ℝˣ) : ℝ)

variable {γ : AlgebraInvolution.Points D.rationalInvolution ℝ} (F₀ : NonEllipticFrame D C γ)

/-- Matrix coordinates in the chosen eigenframe. -/
def inFrame (x : G₁) (τ : E →+* ℝ) : M :=
  ((F₀.basis τ)⁻¹ : Mˣ).val * P x.val τ * F₀.basis τ

theorem inFrame_mul (x y : G₁) (τ : E →+* ℝ) :
    F₀.inFrame (x * y) τ = F₀.inFrame x τ * F₀.inFrame y τ := by
  simp only [inFrame, Subgroup.coe_mul, pointMatrices_mul_apply, mul_assoc,
    Units.mul_inv_cancel_left]

theorem pointMatrices_eq_inFrame (x : G₁) (τ : E →+* ℝ) :
    P x.val τ = F₀.basis τ * F₀.inFrame x τ * ((F₀.basis τ)⁻¹ : Mˣ).val := by
  simp only [inFrame, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]

theorem inFrame_splitPoint (r : ℝˣ) (τ : E →+* ℝ) :
    F₀.inFrame (F₀.splitPoint r) τ = diagonal (F₀.splitEigenvalue r τ) := by
  simp only [inFrame, F₀.pointMatrices_splitPoint, mul_assoc, Units.inv_mul_cancel_left,
    Units.inv_mul, mul_one]

theorem inFrame_similitude (x : G₁) (τ : E →+* ℝ) :
    (F₀.inFrame x τ)ᴴ * similitudeFrameGram (c γ) (F₀.eigenvalue τ) * F₀.inFrame x τ =
      (c x.val : ℂ) • similitudeFrameGram (c γ) (F₀.eigenvalue τ) := by
  let U := F₀.basis τ
  let J := signatureMatrix n (if τ = C.distinguished then n - 1 else n)
  let X := F₀.inFrame x τ
  have hU : (U : M) * X = P x.val τ * U := by
    simp [X, U, inFrame, mul_assoc]
  rw [← F₀.gram τ]
  change Xᴴ * ((U : M)ᴴ * J * U) * X = (c x.val : ℂ) • ((U : M)ᴴ * J * U)
  calc
    _ = ((U : M) * X)ᴴ * J * ((U : M) * X) := by simp only [conjTranspose_mul, mul_assoc]
    _ = (U : M)ᴴ * ((P x.val τ)ᴴ * J * P x.val τ) * U := by
      rw [hU, conjTranspose_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [conjTranspose_pointMatrices_similitude D C]
      simp only [J, Matrix.mul_smul, Matrix.smul_mul]

/-- A fixed split element with distinct eigenvalues `2` and `1/2` on the two
isotropic lines and eigenvalue `1` on their orthogonal complement. -/
def splitElement : G₁ :=
  F₀.splitPoint (Units.mk0 2 (by norm_num))

private theorem splitElement_col {x : G₁} (hx : x ∈ sliceCentralizer D F₀.splitElement.val)
    (i j : Fin n)
    (hij : splitDiagonal F₀.leftIndex F₀.rightIndex 2 i ≠
      splitDiagonal F₀.leftIndex F₀.rightIndex 2 j) :
    F₀.inFrame x C.distinguished i j = 0 := by
  rw [mem_sliceCentralizer_iff_commute, commute_iff_pointMatrices] at hx
  have h := hx C.distinguished
  rw [splitElement, F₀.pointMatrices_splitPoint, commute_conj_diagonal_iff,
    F₀.splitEigenvalue_distinguished] at h
  apply h i j
  norm_num at hij ⊢
  exact hij

private theorem splitElement_blocks {x : G₁} (hx : x ∈ sliceCentralizer D F₀.splitElement.val) :
    (∀ k, k ≠ F₀.leftIndex → F₀.inFrame x C.distinguished k F₀.leftIndex = 0) ∧
    (∀ k, k ≠ F₀.rightIndex → F₀.inFrame x C.distinguished k F₀.rightIndex = 0) ∧
    ∀ j, j ≠ F₀.leftIndex → j ≠ F₀.rightIndex →
      F₀.inFrame x C.distinguished F₀.leftIndex j = 0 ∧
      F₀.inFrame x C.distinguished F₀.rightIndex j = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    apply F₀.splitElement_col hx
    by_cases h : k = F₀.rightIndex
    · subst k
      norm_num [splitDiagonal_left, splitDiagonal_right F₀.indices_ne]
    · norm_num [splitDiagonal_left, splitDiagonal_other hk h]
  · intro k hk
    apply F₀.splitElement_col hx
    by_cases h : k = F₀.leftIndex
    · subst k
      norm_num [splitDiagonal_left, splitDiagonal_right F₀.indices_ne]
    · norm_num [splitDiagonal_right F₀.indices_ne, splitDiagonal_other h hk]
  · intro j hj₀ hj₁
    constructor
    · apply F₀.splitElement_col hx
      norm_num [splitDiagonal_left, splitDiagonal_other hj₀ hj₁]
    · apply F₀.splitElement_col hx
      norm_num [splitDiagonal_right F₀.indices_ne, splitDiagonal_other hj₀ hj₁]

/-- Every element of the centralizer of the fixed split element is a product of an
element of the common regular centralizer and an element of a fixed compact set. -/
theorem exists_compact_mul_cover_splitCentralizer (s₀ : ℝ) :
    ∃ K : Set G₁, IsCompact K ∧
      ∀ x ∈ sliceCentralizer D F₀.splitElement.val,
        ∃ a ∈ sliceCentralizer D (F₀.deformed s₀), ∃ k ∈ K, a * k = x := by
  let R := ‖fun τ : E →+* ℝ => ‖(F₀.basis τ : M)‖ * (n : ℝ) * ‖((F₀.basis τ)⁻¹ : Mˣ).val‖‖
  let K : Set G₁ := {x | ‖P x.val‖ ≤ R}
  have hK : IsClosed K := isClosed_le
    ((continuous_pointMatrices D C).comp continuous_subtype_val).norm continuous_const
  refine ⟨K, isCompact_of_isClosed_of_pointMatrices_norm_le D C hK R (fun x hx => hx), ?_⟩
  intro x hx
  let i₀ := F₀.leftIndex
  let i₁ := F₀.rightIndex
  let τ₀ := C.distinguished
  let α := F₀.inFrame x τ₀ i₀ i₀
  have hN := gram_hyperbolic_apply F₀.indices_ne F₀.left_off F₀.right_off F₀.off_indices
  have hpair := gram_hyperbolic_pair_value hN (F₀.inFrame_similitude x τ₀)
    (F₀.splitElement_blocks hx).1
  have hα : α ≠ 0 := by
    intro e
    rw [show F₀.inFrame x τ₀ i₀ i₀ = 0 from e, star_zero, zero_mul] at hpair
    exact (Complex.ofReal_ne_zero.mpr (multiplier σ x.val).ne_zero) hpair.symm
  let r := Units.mk0 ‖α‖ (norm_ne_zero_iff.mpr hα)
  let a := F₀.splitPoint r
  let k := a⁻¹ * x
  have ha := F₀.splitPoint_mem_sliceCentralizer_deformed r s₀
  have hay : a ∈ sliceCentralizer D F₀.splitElement.val := by
    rw [mem_sliceCentralizer_iff_commute, commute_iff_pointMatrices D C]
    intro τ
    simp only [a, splitElement, F₀.pointMatrices_splitPoint, conj_diagonal_mul_conj_diagonal]
    rw [mul_comm (F₀.splitEigenvalue r τ)]
  have hk := (sliceCentralizer D F₀.splitElement.val).mul_mem
    ((sliceCentralizer D F₀.splitElement.val).inv_mem hay) hx
  have hkα : ‖F₀.inFrame k τ₀ i₀ i₀‖ = 1 := by
    change ‖F₀.inFrame ((F₀.splitPoint r)⁻¹ * x) τ₀ i₀ i₀‖ = 1
    rw [F₀.inFrame_mul, F₀.splitPoint_inv, F₀.inFrame_splitPoint,
      F₀.splitEigenvalue_distinguished, diagonal_mul]
    change ‖splitDiagonal i₀ i₁ (↑((r⁻¹ : ℝˣ) : ℝ)) i₀ * α‖ = 1
    rw [splitDiagonal_left, norm_mul, Complex.norm_real, Units.val_inv_eq_inv_val,
      Real.norm_eq_abs, abs_inv]
    simp [r, abs_norm, hα]
  refine ⟨a, ha, k, ?_, by simp [k]⟩
  change ‖P k.val‖ ≤ R
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro τ
  have hX := F₀.inFrame_similitude k τ
  have hentries (i j : Fin n) : ‖F₀.inFrame k τ i j‖ ≤ 1 := by
    by_cases hτ : τ = τ₀
    · subst τ
      obtain ⟨h₀, h₁, hr⟩ := F₀.splitElement_blocks hk
      exact norm_entry_le_one_of_hyperbolic_gram (abs_multiplier_normOne D k) hN hX hkα h₀ h₁ hr
        i j
    · have hJ := conjTranspose_pointMatrices_similitude D C γ τ
      rw [ite_eq_right hτ] at hJ
      have hd := normSq_eq_of_definite le_rfl hJ (F₀.basis τ) (F₀.intertwine τ)
      have hN' : similitudeFrameGram (c γ) (F₀.eigenvalue τ) = 1 := by
        ext i j
        simp [similitudeFrameGram, hd, Matrix.one_apply]
      apply norm_entry_le_one_of_gram_column (abs_multiplier_normOne D k) hX i j
      · simp [hN']
      · simp [hN']
  have hb := opNorm_le_of_entries hentries
  rw [F₀.pointMatrices_eq_inFrame k τ]
  calc
    _ ≤ ‖(F₀.basis τ : M)‖ * (n : ℝ) * ‖((F₀.basis τ)⁻¹ : Mˣ).val‖ :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _))
    _ ≤ R := by
      refine le_trans (le_abs_self _) ?_
      simpa only [R, Real.norm_eq_abs] using
        norm_le_pi_norm
          (fun τ : E →+* ℝ => ‖(F₀.basis τ : M)‖ * (n : ℝ) * ‖((F₀.basis τ)⁻¹ : Mˣ).val‖) τ

private theorem isSemisimple_diagonal (d : Fin n → ℂ) :
    Module.End.IsSemisimple (toLin' (diagonal d)) := by
  let S := Finset.univ.image d
  let p : ℂ[X] := ∏ z ∈ S, (X - Polynomial.C z)
  have hp : p.Separable :=
    separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
  have h (i : Fin n) : aeval (d i) p = 0 := by
    change (aeval (d i)) (∏ z ∈ S, (X - Polynomial.C z)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i))
    simp
  have hd : aeval (diagonal d) p = 0 := by
    change aeval (diagonalAlgHom ℂ d) p = 0
    rw [aeval_algHom_apply, aeval_pi]
    change diagonal (fun i => aeval (d i) p) = 0
    simp only [h, diagonal_zero]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  change aeval (Matrix.toLinAlgEquiv' (diagonal d)) p = 0
  rw [aeval_algHom_apply, hd, map_zero]

theorem isSemisimple_splitElement : IsSemisimple D C F₀.splitElement.val := by
  intro τ
  let U := F₀.basis τ
  let d := F₀.splitEigenvalue (Units.mk0 2 (by norm_num)) τ
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map Matrix.toLinAlgEquiv'.toMonoidHom U)
  have hP : P F₀.splitElement.val τ * (U : M) = U * diagonal d := by
    simp only [splitElement, F₀.pointMatrices_splitPoint, U, d, mul_assoc, Units.inv_mul, mul_one]
  have h : e.toLinearMap ∘ₗ (diagonal d).toLin' =
      (P F₀.splitElement.val τ).toLin' ∘ₗ e.toLinearMap := by
    change Matrix.toLinAlgEquiv' (U : M) * Matrix.toLinAlgEquiv' (diagonal d) =
      Matrix.toLinAlgEquiv' (P F₀.splitElement.val τ) * Matrix.toLinAlgEquiv' (U : M)
    rw [← map_mul, ← map_mul, hP]
  exact (e.isSemisimple_iff _ _ h).mp (isSemisimple_diagonal d)

private theorem eventually_conj_splitElement_mem_compact {L : Set G₁} (hL : IsCompact L) :
    ∃ B : Set G₁, IsCompact B ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ g : G₁,
      g⁻¹ * normalized σ (F₀.deformed s) * g ∈ L → g⁻¹ * F₀.splitElement * g ∈ B := by
  let i₀ := F₀.leftIndex
  let i₁ := F₀.rightIndex
  let τ₀ := C.distinguished
  let ρ : ℂ := ↑((scale σ γ : ℝ)⁻¹)
  let v (s : ℝ) (i : Fin n) := ρ * F₀.rotatedEigenvalue s τ₀ i
  let w := splitDiagonal i₀ i₁ 2
  let U := F₀.basis τ₀
  let Δ (i : Fin n) (s : ℝ) := ∏ k ∈ Finset.univ.erase i, (v s i - v s k)
  have hv (i : Fin n) : Continuous (fun s => v s i) :=
    continuous_const.mul (continuous_const.mul (continuous_frameRotation _ _ _))
  have hΔ (i : Fin n) : Continuous (Δ i) :=
    continuous_finsetProd _ fun k _ => (hv i).sub (hv k)
  have hΔ₀ (i : Fin n) (hi : Complex.normSq (F₀.eigenvalue τ₀ i) ≠ c γ) : Δ i 0 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hki := (Finset.mem_erase.mp hk).1
    have hr : n ≤ (if τ₀ = C.distinguished then n - 1 else n) + 1 := by
      simpa [τ₀] using (show n ≤ n - 1 + 1 by omega)
    have hd : F₀.eigenvalue τ₀ i ≠ F₀.eigenvalue τ₀ k := fun he =>
      hi (normSq_eq_of_eq_of_ne hr (multiplier σ γ).ne_zero
        (conjTranspose_pointMatrices_similitude D C γ τ₀) _ (F₀.intertwine τ₀) (Ne.symm hki) he)
    have hρ : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale σ γ).ne_zero)
    simp only [v, rotatedEigenvalue, frameRotation_zero, mul_one, sub_ne_zero]
    exact fun h => hd (mul_left_cancel₀ hρ h)
  obtain ⟨R, hR⟩ := hL.bddAbove_image
    (((continuous_pointMatrices D C).comp continuous_subtype_val).norm.continuousOn)
  let R₀ := max R 1
  let term (i : Fin n) (s : ℝ) :=
    ‖(w i - 1) / Δ i s‖ * ∏ k ∈ Finset.univ.erase i, (R₀ + ‖v s k‖)
  let bound (s : ℝ) := 1 + term i₀ s + term i₁ s
  have hterm (i : Fin n) (hi : Δ i 0 ≠ 0) : ContinuousAt (term i) 0 :=
    ((continuousAt_const.div (hΔ i).continuousAt hi).norm).mul
      ((continuous_finsetProd _ fun k _ => continuous_const.add (hv k).norm).continuousAt)
  have h₀ := hΔ₀ i₀ F₀.left_off
  have h₁ := hΔ₀ i₁ F₀.right_off
  have hb : ContinuousAt bound 0 := (continuousAt_const.add (hterm i₀ h₀)).add (hterm i₁ h₁)
  let B : Set G₁ := {x | ‖P x.val‖ ≤ max 1 (bound 0 + 1)}
  have hB : IsClosed B := isClosed_le
    ((continuous_pointMatrices D C).comp continuous_subtype_val).norm continuous_const
  refine ⟨B, isCompact_of_isClosed_of_pointMatrices_norm_le D C hB _ (fun x hx => hx), ?_⟩
  filter_upwards [(hΔ i₀).continuousAt.eventually_ne h₀,
    (hΔ i₁).continuousAt.eventually_ne h₁,
    hb.eventually_lt continuousAt_const (lt_add_one (bound 0))] with s hΔs₀ hΔs₁ hbs g hg
  have hP : P (normalized σ (F₀.deformed s)).val τ₀ =
      U * diagonal (v s) * (U⁻¹ : Mˣ).val := by
    have hv' : (scale σ γ : ℝ)⁻¹ • F₀.rotatedEigenvalue s τ₀ = v s := by
      funext i
      exact RCLike.real_smul_eq_coe_mul _ _
    rw [pointMatrices_normalized, F₀.scale_deformed, F₀.pointMatrices_deformed_conj,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, hv']
  let V := pointMatrixUnitAt D C g.val τ₀
  have hconj (x : G₁) : P (g⁻¹ * x * g).val τ₀ =
      (V⁻¹ : Mˣ).val * P x.val τ₀ * V := by
    change P (g.val⁻¹ * x.val * g.val) τ₀ = _
    rw [pointMatrices_mul_apply D C, pointMatrices_mul_apply D C]
    rfl
  have hx : ‖(V⁻¹ : Mˣ).val * (U * diagonal (v s) * (U⁻¹ : Mˣ).val) * V‖ ≤ R₀ := by
    rw [← hP, ← hconj]
    exact (norm_le_pi_norm (P (g⁻¹ * normalized σ (F₀.deformed s) * g).val) τ₀).trans
      ((hR ⟨_, hg, rfl⟩).trans (le_max_left _ _))
  have hsplit : P F₀.splitElement.val τ₀ = U * diagonal w * (U⁻¹ : Mˣ).val := by
    rw [splitElement, F₀.pointMatrices_splitPoint, F₀.splitEigenvalue_distinguished]
    rfl
  change ‖P (g⁻¹ * F₀.splitElement * g).val‖ ≤ max 1 (bound 0 + 1)
  apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))).mpr
  intro τ
  by_cases hτ : τ = τ₀
  · subst τ
    rw [hconj, hsplit]
    refine (norm_conj_le_of_lagrange U V (v s) w F₀.indices_ne
      (fun _ h₀ h₁ => splitDiagonal_other h₀ h₁ _) hΔs₀ hΔs₁).trans ?_
    refine le_trans ?_ (hbs.le.trans (le_max_right _ _))
    dsimp only [bound, term]
    gcongr
  · have hy : P F₀.splitElement.val τ = 1 := by
      rw [splitElement, F₀.pointMatrices_splitPoint, F₀.splitEigenvalue_of_ne _ hτ,
        diagonal_one', mul_one, Units.mul_inv]
    change ‖P (g.val⁻¹ * F₀.splitElement.val * g.val) τ‖ ≤ _
    rw [pointMatrices_mul_apply D C, pointMatrices_mul_apply D C, hy, mul_one,
      pointMatrices_inv_mul D C]
    exact norm_one_matrix_le.trans (le_max_left _ _)

/-- Conjugators bringing the normalized deformation into a prescribed compact set
lie in a common compact set modulo the centralizer of a regular member. -/
theorem exists_compact_mul_cover_conjugators (s₀ : ℝ) {L : Set G₁} (hL : IsCompact L) :
    ∃ K : Set G₁, IsCompact K ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ g : G₁,
      g⁻¹ * normalized σ (F₀.deformed s) * g ∈ L →
        g ∈ (sliceCentralizer D (F₀.deformed s₀) : Set G₁) * K := by
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let y := F₀.splitElement
  let θ := MonoidHom.id G₁
  let H := twistedCentralizer θ y
  have hH : H = sliceCentralizer D y.val := by
    change twistedCentralizer θ y = twistedCentralizer θ (normalized σ y.val)
    rw [normalized_normOne D]
  have hclosed : IsClosed (Set.range fun g : G₁ => twistedConj θ g y) := by
    have h := isClosed_normalizedOrbit D C y.val F₀.isSemisimple_splitElement
    rw [normalized_normOne D] at h
    exact h
  let o := twistedOrbitFunction θ y id
  have ho : IsClosedEmbedding o :=
    isClosedEmbedding_twistedOrbitFunction_id θ continuous_id y hclosed
  obtain ⟨B, hB, hnear⟩ := F₀.eventually_conj_splitElement_mem_compact hL
  obtain ⟨K₁, hK₁, hq⟩ := leftQuotient_exists_isCompact_image H
    (hH ▸ isClosed_sliceCentralizer D y.val) (ho.isCompact_preimage hB)
  obtain ⟨K₂, hK₂, hcover⟩ := F₀.exists_compact_mul_cover_splitCentralizer s₀
  refine ⟨K₂ * K₁, hK₂.mul hK₁, ?_⟩
  filter_upwards [hnear] with s hs g hg
  have hm : leftQuotientMap H g ∈ o ⁻¹' B := hs g hg
  rw [← hq] at hm
  obtain ⟨k, hk, hkg⟩ := hm
  have hmem : g * k⁻¹ ∈ H := (leftQuotient_mk_eq_mk_iff H k g).mp hkg
  obtain ⟨a, ha, b, hb, hab⟩ := hcover _ (hH ▸ hmem)
  refine ⟨a, ha, b * k, ⟨b, hb, k, hk, rfl⟩, ?_⟩
  change a * (b * k) = g
  rw [← mul_assoc, hab, inv_mul_cancel_right]

end NonEllipticFrame

end Langlands.Shimura.KottwitzReal
