import Langlands.Shimura.Unitary.SignatureBoostSmooth

/-!
# Tangent and trace pairing in boost coordinates

At the zero rectangular block, the boost derivative occupies the two cross
blocks. The trace pairing on the diagonal and cross directions splits into
three summands.
-/

open Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Pos" => Matrix α α ℂ
local notation "Neg" => Matrix β β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ

/-- Assemble two diagonal directions and a rectangular cross direction. -/
def signatureBoostBlockTangent : Cross × (Pos × Neg) →L[ℝ] Full :=
  ({ toFun := fun x => fromBlocks x.2.1 x.1 x.1ᴴ x.2.2
     map_add' x y := by
       simp only [Prod.fst_add, Prod.snd_add, fromBlocks_add, conjTranspose_add]
     map_smul' c x := by
       change fromBlocks (c • x.2.1) (c • x.1) (c • x.1)ᴴ (c • x.2.2) =
         c • fromBlocks x.2.1 x.1 x.1ᴴ x.2.2
       rw [fromBlocks_smul, conjTranspose_smul, star_trivial] } :
    Cross × (Pos × Neg) →ₗ[ℝ] Full).toContinuousLinearMap

omit [DecidableEq α] [DecidableEq β] in
@[simp]
theorem signatureBoostBlockTangent_apply (B : Cross) (A : Pos) (D : Neg) :
    signatureBoostBlockTangent (B, (A, D)) = fromBlocks A B Bᴴ D := rfl

/-- The tangent map on the rectangular factor. -/
def signatureBoostTangent : Cross →L[ℝ] Full :=
  signatureBoostBlockTangent.comp (ContinuousLinearMap.inl ℝ Cross (Pos × Neg))

omit [DecidableEq α] [DecidableEq β] in
@[simp]
theorem signatureBoostTangent_apply (B : Cross) :
    signatureBoostTangent B = fromBlocks 0 B Bᴴ 0 := rfl

private theorem hasFDerivAt_zero_of_even {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : DifferentiableAt ℝ f 0) (heven : ∀ x, f (-x) = f x) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  let L := fderiv ℝ f (0 : E)
  have h : HasFDerivAt f L 0 := hf.hasFDerivAt
  have h' : HasFDerivAt f L (-(0 : E)) := by simpa only [neg_zero] using h
  have hn := h'.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
  have heven' : f ∘ (fun x : E => -x) = f := funext heven
  have hneg : HasFDerivAt f (-L) 0 := by
    simpa only [id_eq, heven', ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] using hn
  have he := hneg.unique h
  have hsum : L + L = 0 := calc
    _ = -L + L := congrArg (· + L) he.symm
    _ = 0 := neg_add_cancel L
  have hz : L = 0 :=
    (smul_eq_zero.mp ((two_smul ℝ L).trans hsum)).resolve_left two_ne_zero
  simpa only [hz] using h

omit [DecidableEq α] in
private theorem signatureBoostLower_neg (B : Cross) :
    signatureBoostLower (-B) = signatureBoostLower B := by
  simp [signatureBoostLower, conjTranspose_neg]

private theorem signatureBoostUpper_neg (B : Cross) :
    signatureBoostUpper (-B) = signatureBoostUpper B := by
  simp [signatureBoostUpper, signatureBoostLower_neg, conjTranspose_neg]

/-- The two diagonal blocks have zero derivative at the identity. -/
theorem hasFDerivAt_signatureBoostMatrix_zero :
    HasFDerivAt (signatureBoostMatrix : Cross → Full) signatureBoostTangent 0 := by
  have hA : HasFDerivAt (signatureBoostUpper : Cross → Pos) 0 0 :=
    hasFDerivAt_zero_of_even (contDiff_signatureBoostUpper.differentiable (by simp) _)
      signatureBoostUpper_neg
  have hD : HasFDerivAt (signatureBoostLower : Cross → Neg) 0 0 :=
    hasFDerivAt_zero_of_even (contDiff_signatureBoostLower.differentiable (by simp) _)
      signatureBoostLower_neg
  let T : Cross × (Pos × Neg) →L[ℝ] Full := signatureBoostBlockTangent
  have h := T.hasFDerivAt.comp (0 : Cross) ((hasFDerivAt_id (0 : Cross)).prodMk (hA.prodMk hD))
  have hL : T.comp ((ContinuousLinearMap.id ℝ Cross).prod
      ((0 : Cross →L[ℝ] Pos).prod (0 : Cross →L[ℝ] Neg))) = signatureBoostTangent := by
    ext1 B
    rfl
  rw [hL] at h
  exact h

omit [DecidableEq α] [DecidableEq β] in
private theorem trace_fromBlocks_eq (A : Pos) (B : Cross) (C : Matrix β α ℂ) (D : Neg) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  rw [trace, Fintype.sum_sum_type]
  rfl

omit [DecidableEq α] [DecidableEq β] in
private theorem re_trace_cross (B C : Cross) :
    (trace (Bᴴ * C)).re =
      ∑ a : α, ∑ b : β, ((B a b).re * (C a b).re + (B a b).im * (C a b).im) := by
  simp only [trace, diag_apply, mul_apply, Complex.re_sum, conjTranspose_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq α] [DecidableEq β] in
/-- The real trace form is the sum of the two diagonal trace forms and twice
the Euclidean pairing on the complex cross-block entries. -/
theorem re_trace_signatureBoostBlockTangent_mul
    (B C : Cross) (A A' : Pos) (D D' : Neg) :
    (trace (signatureBoostBlockTangent (B, (A, D)) *
      signatureBoostBlockTangent (C, (A', D')))).re =
      (trace (A * A')).re + (trace (D * D')).re +
        2 * ∑ a : α, ∑ b : β, ((B a b).re * (C a b).re + (B a b).im * (C a b).im) := by
  have h : (trace (B * Cᴴ)).re = (trace (Bᴴ * C)).re := by
    rw [trace_mul_comm B Cᴴ]
    have hstar := congrArg Complex.re (trace_conjTranspose (Bᴴ * C))
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_re] using hstar
  simp only [signatureBoostBlockTangent_apply, fromBlocks_multiply, trace_fromBlocks_eq,
    trace_add, Complex.add_re, h, re_trace_cross]
  ring

end

end Langlands.Shimura
