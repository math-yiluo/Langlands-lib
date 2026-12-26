import Langlands.Endoscopy.Tempered.PfaffianGradientStatement
import Langlands.Endoscopy.Tempered.PfaffianLineProof
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Differentiating the paired alternating sum -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
open scoped Matrix.Norms.Elementwise
namespace PfaffianGradient

variable {F ι : Type*} [NontriviallyNormedField F] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem tr_neg (H X : Matrix ι ι F) (hh : Hᵀ = -H) :
    trace (H * Xᵀ) = -trace (H * X) := by
  rw [← trace_transpose_mul, hh, transpose_transpose, Matrix.neg_mul, trace_neg]

omit [DecidableEq ι] in
private theorem skew_ext [CharZero F] {H K : Matrix ι ι F} (hh : Hᵀ = -H) (hk : Kᵀ = -K)
    (h : ∀ X : Matrix ι ι F, Xᵀ = -X → trace (H * X) = trace (K * X)) : H = K := by
  apply ext_iff_trace_mul_left.mpr
  intro X
  have he := h (X - Xᵀ) (by rw [transpose_sub, transpose_transpose, neg_sub])
  rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, tr_neg _ _ hh, tr_neg _ _ hk,
    sub_neg_eq_add, sub_neg_eq_add, ← two_mul, ← two_mul] at he
  rw [trace_mul_comm X, trace_mul_comm X]
  exact mul_left_cancel₀ two_ne_zero he

private def rep (l : Matrix ι ι F →L[F] F) : Matrix ι ι F :=
  Matrix.of fun i j => l (single j i 1)

private theorem rep_trace (l : Matrix ι ι F →L[F] F) (X : Matrix ι ι F) :
    l X = trace (rep l * X) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => rw [map_add, Matrix.mul_add, trace_add, hx, hy]
  | h_std_basis i j a =>
    rw [show single i j a = a • single i j (1 : F) by simp [smul_single], map_smul,
      Matrix.mul_smul, trace_smul, trace_mul_single]
    simp [rep]

private theorem skew_rep [CharZero F] (l : Matrix ι ι F →L[F] F)
    (X : Matrix ι ι F) (hx : Xᵀ = -X) :
    l X = trace (((2 : F)⁻¹ • (rep l - (rep l)ᵀ)) * X) := by
  have he : trace ((rep l)ᵀ * X) = -trace (rep l * X) := by
    rw [← trace_transpose_mul, transpose_transpose, hx, Matrix.mul_neg, trace_neg]
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.sub_mul, trace_sub, he, sub_neg_eq_add,
    ← two_mul, inv_mul_cancel_left₀ two_ne_zero, rep_trace]

private theorem analytic [CompleteSpace F] {m : ℕ} (e : Option (Fin m) × Bool ≃ ι)
    (A : Matrix ι ι F) : AnalyticAt F (pfaffianSum e) A := by
  unfold pfaffianSum
  apply Finset.analyticAt_fun_sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro j _
  exact (Matrix.entryLinearMap F F (σ (e (j,false))) (σ (e (j,true)))).toContinuousLinearMap.analyticAt A

end PfaffianGradient

open PfaffianGradient

theorem pfaffianGradient : PfaffianGradientStatement := by
  intro F _ _ _ ι _ _ m e P
  let H := fun A => (2 : F)⁻¹ • (rep (fderiv F P A) - (rep (fderiv F P A))ᵀ)
  have hs (A) : (H A)ᵀ = -H A := by
    unfold H
    rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  have ht (A Y : Matrix ι ι F) (hy : Yᵀ = -Y) :
      fderiv F P A Y = trace (H A * Y) := skew_rep _ Y hy
  have hl (A Y : Matrix ι ι F) (hy : Yᵀ = -Y) :
      HasDerivAt (fun t : F => P (A + t • Y)) (trace (H A * Y)) 0 := by
    have hd : HasDerivAt (fun t : F => A + t • Y) Y 0 := by
      have h := ((hasDerivAt_id' (0 : F)).smul_const Y).const_add A
      rw [one_smul] at h
      exact h
    have hf : HasFDerivAt P (fderiv F P A) (A + (0 : F) • Y) := by
      rw [zero_smul, add_zero]
      exact (analytic e A).hasStrictFDerivAt.hasFDerivAt
    rw [← ht A Y hy]
    exact hf.comp_hasDerivAt 0 hd
  refine ⟨H, ?_, fun A => ⟨(analytic e A).hasStrictFDerivAt, hs A, ht A, ?_, ?_, ?_⟩⟩
  · have hc : Continuous (fderiv F P) := continuous_iff_continuousAt.mpr fun A =>
      (analytic e A).fderiv.continuousAt
    have hr : Continuous (fun A => rep (fderiv F P A)) := by
      apply continuous_matrix
      intro i j
      exact hc.clm_apply (continuous_const (y := single j i 1))
    exact (continuous_const (y := (2 : F)⁻¹)).smul (hr.sub hr.matrix_transpose)
  · intro ha hr h
    obtain ⟨Y,hy,he⟩ := pfaffianLine m e A ha hr
    have hd := hl A Y hy
    have hf : (fun t : F => P (A + t • Y)) = (fun t => P A + t) := funext he
    rw [hf, h, zero_mul, trace_zero] at hd
    exact zero_ne_one (hd.unique ((hasDerivAt_id' (0 : F)).const_add (P A)))
  · intro g hg
    apply skew_ext (by simp [transpose_mul, hs, Matrix.mul_assoc]) (hs A)
    intro Y hy
    have hd := hl (gᵀ * A * g) (gᵀ * Y * g) (by simp [transpose_mul, hy, Matrix.mul_assoc])
    have he (t : F) : P (gᵀ * A * g + t • (gᵀ * Y * g)) = P (A + t • Y) := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hg,
        one_mul] using (pfaffianSum_laws e (A + t • Y)).1 g
    rw [funext he] at hd
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm g, Matrix.mul_assoc]
    exact hd.unique (hl A Y hy)
  · intro c hc
    apply skew_ext (hs _) (by rw [transpose_smul, hs, smul_neg])
    intro Y hy
    have hd := hl (c • A) (c • Y) (by rw [transpose_smul, hy, smul_neg])
    have he (t : F) : P (c • A + t • c • Y) = c ^ (m+1) * P (A + t • Y) := by
      rw [smul_comm t c, ← smul_add]
      simpa using (pfaffianSum_laws e (A + t • Y)).2 c
    rw [funext he] at hd
    have ha := hd.unique ((hl A Y hy).const_mul (c ^ (m+1)))
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, pow_succ', mul_assoc] at ha
    conv_rhs => rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact mul_left_cancel₀ hc ha

end Langlands.Endoscopy.Tempered
