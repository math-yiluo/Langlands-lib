import Langlands.Analysis.TraceNormBoundsStatement
import Langlands.Analysis.TraceNormBasisProof
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Diagonal, ideal and series estimates for the trace norm -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

universe u v w z t

variable {E : Type u} {ι : Type v} {F : Type w} {κ : Type z}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem sum_abs_coefficients_le (c : HilbertBasis κ ℂ F) (s : Finset κ) (x y : F) :
    ∑ i ∈ s, ‖⟪c i, x⟫_ℂ‖ * ‖⟪c i, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp
  rw [mul_pow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ?_
  exact mul_le_mul (c.orthonormal.sum_inner_products_le x) (c.orthonormal.sum_inner_products_le y)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- Pass a bound for a finite sum of norms through a common summation index. -/
private theorem sum_norm_le_of_hasSum (s : Finset κ) {a : κ → ι → ℂ} {d : κ → ℂ}
    {f : ι → ℝ} {M : ℝ} (h : ∀ i, HasSum (a i) (d i)) (hf : HasSum f M)
    (hle : ∀ j, ∑ i ∈ s, ‖a i j‖ ≤ f j) : ∑ i ∈ s, ‖d i‖ ≤ M := by
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun i _ => (h i).norm) hf (fun r => ?_)
  refine (Finset.sum_le_sum fun i _ => norm_sum_le r _).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hle j

/-- Expand the middle space of `X ∘ Y` in `b`, and use Bessel in `c` for each term. -/
private theorem sum_abs_diagonal_comp_le (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F)
    (s : Finset κ) (X : E →L[ℂ] F) (Y : F →L[ℂ] E) {f : ι → ℝ} {M : ℝ}
    (hf : HasSum f M) (hle : ∀ j, ‖X (b j)‖ * ‖Y.adjoint (b j)‖ ≤ f j) :
    ∑ i ∈ s, ‖⟪c i, X (Y (c i))⟫_ℂ‖ ≤ M := by
  have h (i : κ) : HasSum (fun j => ⟪c i, X (b j)⟫_ℂ * ⟪Y.adjoint (b j), c i⟫_ℂ)
      ⟪c i, X (Y (c i))⟫_ℂ := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using
      b.hasSum_inner_mul_inner (X.adjoint (c i)) (Y (c i))
  refine sum_norm_le_of_hasSum s h hf (fun j => ?_)
  simp only [norm_mul, norm_inner_symm (Y.adjoint (b j))]
  exact (sum_abs_coefficients_le c s _ _).trans (hle j)

/-- The left modulus is obtained by precomposing with a contraction. -/
private theorem modulus_as_comp_contraction (A : E →L[ℂ] E) :
    ∃ U : E →L[ℂ] E, ‖U‖ ≤ 1 ∧ leftModulus A = A.comp U := by
  let L := leftModulus A
  have hL : L.adjoint = L :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg (A * star A))).isSelfAdjoint
  have hn (x : E) : ‖A.adjoint x‖ = ‖L x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
      ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hL]
    change (inner ℂ x ((A * star A) x)).re = (inner ℂ x ((L * L) x)).re
    rw [show L * L = A * star A from CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg A)]
  obtain ⟨W, hW, hA⟩ := leftModulusFactorization E A
  change A = L.comp W at hA
  have ha : A.adjoint = W.adjoint.comp L := by
    simpa only [ContinuousLinearMap.adjoint_comp, hL] using congrArg ContinuousLinearMap.adjoint hA
  have hw : W.comp A.adjoint = L := by
    ext x
    change W (A.adjoint x) = L x
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
    · exact (W.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hW).trans_eq (hn x))
    · rw [← W.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, ← ha,
        inner_self_eq_norm_sq, hn]
  refine ⟨W.adjoint, by simpa only [LinearIsometryEquiv.norm_map] using hW, ?_⟩
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hL] using
    congrArg ContinuousLinearMap.adjoint hw.symm

/-- Testing the absolute diagonal after arbitrary contractive precomposition suffices. -/
private theorem traceNorm_of_diagonal_bound (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) {M : ℝ}
    (h : ∀ U : E →L[ℂ] E, ‖U‖ ≤ 1 → ∀ s : Finset ι,
      ∑ i ∈ s, ‖⟪b i, A (U (b i))⟫_ℂ‖ ≤ M) :
    IsTraceClass A ∧ traceNormIn b A ≤ M := by
  obtain ⟨U, hU, hL⟩ := modulus_as_comp_contraction A
  have hle (s : Finset ι) : ∑ i ∈ s, (⟪b i, leftModulus A (b i)⟫_ℂ).re ≤ M := by
    rw [hL]
    exact (Finset.sum_le_sum fun i _ => Complex.re_le_norm _).trans (h U hU s)
  have hs := summable_of_sum_le (fun i =>
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg (A * star A))).re_inner_nonneg_right (b i)) hle
  exact ⟨(traceNormBasisIndependence E A ι ι b b).1.mpr hs, hs.tsum_le_of_sum_le hle⟩

private theorem sum_abs_diagonal_sandwich_le (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F)
    (s : Finset κ) (A : E →L[ℂ] E) (hA : IsTraceClass A)
    (B : E →L[ℂ] F) (C : F →L[ℂ] E) {p q : ℝ} (hp : ‖B‖ ≤ p) (hq : ‖C‖ ≤ q) :
    ∑ i ∈ s, ‖⟪c i, B (A (C (c i)))⟫_ℂ‖ ≤ p * traceNormIn b A * q := by
  let S := CFC.sqrt (leftModulus A)
  have hS : S.adjoint = S :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg (leftModulus A))).isSelfAdjoint
  have hsq : S * S = leftModulus A :=
    CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg (A * star A))
  have hd (x : E) : (⟪x, leftModulus A x⟫_ℂ).re = ‖S x‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hS]
    change _ = (⟪x, (S * S) x⟫_ℂ).re
    rw [hsq]
  obtain ⟨W, hW, hw⟩ := leftModulusFactorization E A
  have hwc : ‖W.comp C‖ ≤ q :=
    (W.opNorm_comp_le C).trans ((mul_le_of_le_one_left (norm_nonneg _) hW).trans hq)
  have hsum := ((traceNormBasisIndependence E A ι ι b b).1.mp hA).hasSum
  have hfac (x : E) : A x = S (S (W x)) := by
    change A x = (S * S) (W x)
    rw [hsq, ← ContinuousLinearMap.comp_apply, ← hw]
  simp only [hfac]
  refine sum_abs_diagonal_comp_le b c s (B.comp S) (S.comp (W.comp C))
    ((hsum.mul_left p).mul_right q) (fun j => ?_)
  rw [ContinuousLinearMap.adjoint_comp, hS, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hd]
  have h₁ : ‖B (S (b j))‖ ≤ p * ‖S (b j)‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have h₂ : ‖(W.comp C).adjoint (S (b j))‖ ≤ q * ‖S (b j)‖ := by
    refine ((W.comp C).adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hwc (norm_nonneg _)
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  rw [sq]
  ac_rfl

private theorem sum_abs_diagonal_finiteRank_le (b : HilbertBasis ι ℂ E) (s : Finset ι)
    (T U : E →L[ℂ] E) [FiniteDimensional ℂ T.toLinearMap.range] (hU : ‖U‖ ≤ 1) :
    ∑ i ∈ s, ‖⟪b i, T (U (b i))⟫_ℂ‖ ≤ (Module.finrank ℂ T.toLinearMap.range : ℝ) * ‖T‖ := by
  let R := T.toLinearMap.range
  let Y : E →L[ℂ] R := T.codRestrict R (fun x => ⟨x, rfl⟩)
  let c := (stdOrthonormalBasis ℂ R).toHilbertBasis
  have hY : ‖Y‖ ≤ ‖T‖ := Y.opNorm_le_bound (norm_nonneg _) (fun x => T.le_opNorm x)
  have hyu : ‖Y.comp U‖ ≤ ‖T‖ :=
    (Y.opNorm_comp_le U).trans ((mul_le_of_le_one_right (norm_nonneg _) hU).trans hY)
  have hf : HasSum (fun _ : Fin (Module.finrank ℂ R) => ‖T‖)
      ((Module.finrank ℂ R : ℝ) * ‖T‖) := by
    simpa using hasSum_fintype (fun _ : Fin (Module.finrank ℂ R) => ‖T‖)
  refine sum_abs_diagonal_comp_le c b s R.subtypeL (Y.comp U) hf (fun j => ?_)
  change ‖c j‖ * ‖(Y.comp U).adjoint (c j)‖ ≤ ‖T‖
  rw [c.orthonormal.norm_eq_one, one_mul]
  refine ((Y.comp U).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map, c.orthonormal.norm_eq_one, mul_one]
  exact hyu

/-- Absolute diagonal domination, the two-sided ideal bound and the rank-weighted
estimate for an operator-norm sum of finite-rank operators. -/
theorem traceNormBounds : TraceNormBoundsStatement.{u, v, w, z, t} := by
  intro E _ _ _ ι b A
  constructor
  · intro hA
    obtain ⟨hdiag, htr⟩ := operatorTraceBasis E A ι b hA
    refine ⟨?_, hdiag.tsum_le_of_sum_le (fun s => ?_), ?_⟩
    · rw [htr, traceIn]
      exact norm_tsum_le_tsum_norm hdiag
    · simpa only [ContinuousLinearMap.id_apply, one_mul, mul_one] using
        sum_abs_diagonal_sandwich_le b b s A hA (ContinuousLinearMap.id ℂ E)
          (ContinuousLinearMap.id ℂ E) ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le
    · intro F _ _ _ κ c B C
      refine traceNorm_of_diagonal_bound c _ (fun U hU s => ?_)
      exact sum_abs_diagonal_sandwich_le b c s A hA B (C.comp U) le_rfl
        ((C.opNorm_comp_le U).trans (mul_le_of_le_one_right (norm_nonneg _) hU))
  · intro J T hfin hweight hsum
    refine traceNorm_of_diagonal_bound b A (fun U hU s => ?_)
    have h (i : ι) : HasSum (fun j => ⟪b i, T j (U (b i))⟫_ℂ) ⟪b i, A (U (b i))⟫_ℂ :=
      hsum.mapL ((innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ E (U (b i))))
    refine sum_norm_le_of_hasSum s h hweight.hasSum (fun j => ?_)
    let : FiniteDimensional ℂ (T j).toLinearMap.range := hfin j
    exact sum_abs_diagonal_finiteRank_le b s (T j) U hU

end Langlands.Analysis.OperatorIdeals
