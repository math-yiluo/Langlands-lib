import Langlands.Shimura.Unitary.SignatureBoostAction
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# The imaginary trace pairing in rectangular coordinates

The imaginary trace form on negative frames descends through the right
unitary action. Its pullback to the Hermitian section is the constant
pairing on the rectangular matrix space.
-/

open Matrix
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

section MatrixDerivatives

variable {l m n E : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq l] in
private theorem fderiv_matrixMul_apply {f : E → Matrix l m ℂ} {h : E → Matrix m n ℂ}
    {x : E} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (z : E) :
    fderiv ℝ (fun y => f y * h y) x z =
      f x * fderiv ℝ h x z + fderiv ℝ f x z * h x := by
  let e : (Matrix m n ℂ →ₗ[ℝ] Matrix l n ℂ) ≃ₗ[ℝ]
      (Matrix m n ℂ →L[ℝ] Matrix l n ℂ) := LinearMap.toContinuousLinearMap
  let M : Matrix l m ℂ →L[ℝ] Matrix m n ℂ →L[ℝ] Matrix l n ℂ :=
    (e.toLinearMap.comp (mulLinearMap ℝ)).toContinuousLinearMap
  exact congrArg (fun L : E →L[ℝ] Matrix l n ℂ => L z)
    (M.hasFDerivAt_of_bilinear hf.hasFDerivAt hh.hasFDerivAt).fderiv

private theorem fderiv_matrixConjTranspose_apply {f : E → Matrix l m ℂ}
    {x : E} (hf : DifferentiableAt ℝ f x) (z : E) :
    fderiv ℝ (fun y => (f y)ᴴ) x z = (fderiv ℝ f x z)ᴴ := by
  let c : Matrix l m ℂ →L[ℝ] Matrix m l ℂ := matrixConjTransposeCLM
  exact congrArg (fun L : E →L[ℝ] Matrix m l ℂ => L z)
    (c.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

end MatrixDerivatives

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "Full" => Matrix (α ⊕ β) (α ⊕ β) ℂ
local notation "Neg" => Matrix β β ℂ
local notation "Frame" => Matrix (α ⊕ β) β ℂ
local notation "J" => signatureSplitForm α β

/-- The imaginary trace pairing on the rectangular matrix space. -/
def signatureBoostTraceForm : LinearMap.BilinForm ℝ Cross :=
  let L : Neg →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap.comp (traceLinearMap β ℝ ℂ)
  (mulLinearMap ℝ).compr₂ L |>.comp
    (matrixConjTransposeCLM : Cross →L[ℝ] Matrix β α ℂ).toLinearMap

omit [DecidableEq α] [DecidableEq β] in
@[simp]
theorem signatureBoostTraceForm_apply (U V : Cross) :
    signatureBoostTraceForm U V = (trace (Uᴴ * V)).im :=
  rfl

private def frameTrace (U V : Frame) : ℝ :=
  (trace (Uᴴ * J * V)).im

omit [Fintype α] [Fintype β] in
private theorem signatureSplitForm_hermitian : Jᴴ = J := by
  simp [signatureSplitForm, fromBlocks_conjTranspose]

omit [DecidableEq β] in
private theorem trace_mul_im_eq_zero {A B : Neg} (h : (A * B)ᴴ = B * A) :
    (trace (A * B)).im = 0 := by
  have hr : star (trace (A * B)) = trace (A * B) := by
    rw [← trace_conjTranspose, h, trace_mul_comm]
  have hi := congrArg Complex.im hr
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

private theorem frameTrace_swap (U V : Frame) : frameTrace V U = -frameTrace U V := by
  have h : (Uᴴ * J * V)ᴴ = Vᴴ * J * U := by
    simp only [conjTranspose_mul, signatureSplitForm_hermitian, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  unfold frameTrace
  rw [← h, trace_conjTranspose, Complex.star_def, Complex.conj_im]

private theorem frameTrace_add_left (U V W : Frame) :
    frameTrace (U + V) W = frameTrace U W + frameTrace V W := by
  simp only [frameTrace, conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_im]

private theorem frameTrace_add_right (U V W : Frame) :
    frameTrace U (V + W) = frameTrace U V + frameTrace U W := by
  simp only [frameTrace, Matrix.mul_add, trace_add, Complex.add_im]

private theorem frameTrace_left_mul {g : Full} (hg : gᴴ * J * g = J) (U V : Frame) :
    frameTrace (g * U) (g * V) = frameTrace U V := by
  have h : (g * U)ᴴ * J * (g * V) = Uᴴ * (gᴴ * J * g) * V := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [frameTrace, frameTrace, h, hg]

private theorem frameTrace_right_mul {v : Neg} (hv : v * vᴴ = 1) (U V : Frame) :
    frameTrace (U * v) (V * v) = frameTrace U V := by
  have h : (U * v)ᴴ * J * (V * v) = vᴴ * (Uᴴ * J * V * v) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [frameTrace, frameTrace, h, trace_mul_comm, Matrix.mul_assoc _ v vᴴ, hv, Matrix.mul_one]

private theorem frameTrace_vertical_left {Q V : Frame} {K : Neg} (hK : Kᴴ = -K)
    (hV : (Qᴴ * J * V)ᴴ = -(Qᴴ * J * V)) :
    frameTrace (Q * K) V = 0 := by
  have h : (Q * K)ᴴ * J * V = Kᴴ * (Qᴴ * J * V) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [frameTrace, h, hK, Matrix.neg_mul, trace_neg, Complex.neg_im]
  rw [trace_mul_im_eq_zero (by simp only [conjTranspose_mul, hK, hV, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]), neg_zero]

private theorem frameTrace_add_vertical {Q U V : Frame} {K L : Neg}
    (hQ : Qᴴ * J * Q = -1) (hU : (Qᴴ * J * U)ᴴ = -(Qᴴ * J * U))
    (hV : (Qᴴ * J * V)ᴴ = -(Qᴴ * J * V)) (hK : Kᴴ = -K) (hL : Lᴴ = -L) :
    frameTrace (U + Q * K) (V + Q * L) = frameTrace U V := by
  have hQL : (Qᴴ * J * (Q * L))ᴴ = -(Qᴴ * J * (Q * L)) := by
    rw [← Matrix.mul_assoc, hQ, Matrix.neg_mul, Matrix.one_mul, conjTranspose_neg, hL]
  simp only [frameTrace_add_left, frameTrace_add_right, frameTrace_vertical_left hK hV,
    frameTrace_vertical_left hK hQL, frameTrace_swap (Q * L) U,
    frameTrace_vertical_left hL hU, neg_zero, add_zero]

private def fromRowsCLM : Cross × Neg →L[ℝ] Frame :=
  ({ toFun := fun p => fromRows p.1 p.2
     map_add' := fun p q => by ext (i | i) j <;> rfl
     map_smul' := fun c p => by ext (i | i) j <;> rfl } :
    Cross × Neg →ₗ[ℝ] Frame).toContinuousLinearMap

private theorem contDiff_signatureBoostFrame :
    ContDiff ℝ ∞ (signatureBoostFrame : Cross → Frame) := by
  let L : Cross × Neg →L[ℝ] Frame := fromRowsCLM
  exact L.contDiff.comp (contDiff_id.prodMk contDiff_signatureBoostLower)

private theorem fderiv_signatureBoostFrame_apply (B U : Cross) :
    fderiv ℝ (signatureBoostFrame : Cross → Frame) B U =
      fromRows U (fderiv ℝ (signatureBoostLower : Cross → Neg) B U) := by
  have h := (contDiff_signatureBoostLower.differentiable (by simp) B).hasFDerivAt
  let L : Cross × Neg →L[ℝ] Frame := fromRowsCLM
  exact congrArg (fun L : Cross →L[ℝ] Frame => L U)
    (L.hasFDerivAt.comp B ((hasFDerivAt_id B).prodMk h)).fderiv

private theorem fderiv_signatureBoostLower_hermitian (B U : Cross) :
    (fderiv ℝ (signatureBoostLower : Cross → Neg) B U)ᴴ =
      fderiv ℝ (signatureBoostLower : Cross → Neg) B U := by
  have h := contDiff_signatureBoostLower.differentiable (by simp) B
  rw [← fderiv_matrixConjTranspose_apply h,
    show (fun C : Cross => (signatureBoostLower C)ᴴ) = signatureBoostLower from
      funext fun C => (signatureBoostLower_posDef C).isHermitian.eq]

private theorem frameTrace_fderiv_signatureBoostFrame (B U V : Cross) :
    frameTrace (fderiv ℝ (signatureBoostFrame : Cross → Frame) B U)
      (fderiv ℝ (signatureBoostFrame : Cross → Frame) B V) = signatureBoostTraceForm U V := by
  let dD := fderiv ℝ (signatureBoostLower : Cross → Neg) B
  have hU : (dD U)ᴴ = dD U := fderiv_signatureBoostLower_hermitian B U
  have hV : (dD V)ᴴ = dD V := fderiv_signatureBoostLower_hermitian B V
  simp only [frameTrace, fderiv_signatureBoostFrame_apply, signatureFrameGram_fromRows,
    signatureBoostTraceForm_apply, trace_sub, Complex.sub_im]
  change _ - (trace ((dD U)ᴴ * dD V)).im = _
  rw [hU, trace_mul_im_eq_zero (by rw [conjTranspose_mul, hU, hV]), sub_zero]

private theorem fderiv_signatureBoostFrame_tangent (B U : Cross) :
    ((signatureBoostFrame B)ᴴ * J * fderiv ℝ (signatureBoostFrame : Cross → Frame) B U)ᴴ =
      -((signatureBoostFrame B)ᴴ * J * fderiv ℝ (signatureBoostFrame : Cross → Frame) B U) := by
  let Q : Cross → Frame := signatureBoostFrame
  let c : Frame →L[ℝ] Matrix β (α ⊕ β) ℂ := matrixConjTransposeCLM
  have hQ : ContDiff ℝ ∞ Q := contDiff_signatureBoostFrame
  have hQc : ContDiff ℝ ∞ (fun C => (Q C)ᴴ) := c.contDiff.comp hQ
  have hL : ContDiff ℝ ∞ (fun C => (Q C)ᴴ * J) :=
    contDiff_matrixMul.comp (hQc.prodMk contDiff_const)
  have hfun : (fun C => (Q C)ᴴ * J * Q C) = fun _ => -1 :=
    funext signatureBoostFrame_gram
  have hz : fderiv ℝ (fun C => (Q C)ᴴ * J * Q C) B U = 0 := by rw [hfun]; simp
  rw [fderiv_matrixMul_apply (hL.differentiable (by simp) B) (hQ.differentiable (by simp) B),
    fderiv_matrixMul_apply (hQc.differentiable (by simp) B) (differentiableAt_const _),
    fderiv_matrixConjTranspose_apply (hQ.differentiable (by simp) B),
    fderiv_const_apply, _root_.zero_apply, Matrix.mul_zero, zero_add] at hz
  change ((Q B)ᴴ * J * fderiv ℝ Q B U)ᴴ = -((Q B)ᴴ * J * fderiv ℝ Q B U)
  simp only [conjTranspose_mul, signatureSplitForm_hermitian, conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left (by simpa only [Matrix.mul_assoc, add_comm] using hz)

/-- The real derivative of left multiplication in rectangular coordinates
preserves the constant imaginary trace form. -/
theorem signatureBoostTraceForm_fderiv_action {g : Full} (hg : gᴴ * J * g = J)
    (B U V : Cross) :
    let d := fderiv ℝ (signatureBoostAction g) B
    signatureBoostTraceForm (d U) (d V) = signatureBoostTraceForm U V := by
  let A := signatureBoostAction g
  let Q : Cross → Frame := signatureBoostFrame
  let F : Cross → Full := fun C => g * signatureBoostMatrix C
  let e : Full →L[ℝ] Neg := matrixSubmatrixCLM Sum.inr Sum.inr
  let v : Cross → Neg := fun C => signatureFrameUnitary (e (F C))
  let K : Cross → Neg := fun Z => fderiv ℝ v B Z * (v B)ᴴ
  have hA := (contDiff_signatureBoostAction hg).differentiable (by simp) B
  have hQ : Differentiable ℝ Q := contDiff_signatureBoostFrame.differentiable (by simp)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_matrixMul.comp (contDiff_const.prodMk contDiff_signatureBoostMatrix)
  have hunit (C : Cross) : IsUnit (e (F C)) :=
    isUnit_toBlocks₂₂_of_signatureSplitForm
      (signatureSplitForm_preserves_mul hg (signatureBoostMatrix_preserves C))
  have hv : DifferentiableAt ℝ v B := by
    have h := (contDiffAt_signatureFrameUnitary (hunit B)).comp B
      (e.contDiff.contDiffAt.comp B hF.contDiffAt)
    exact h.differentiableAt (by simp)
  have hvstar (C : Cross) : v C * (v C)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (signatureFrameUnitary_mem (hunit C))
  have hK (Z : Cross) : (K Z)ᴴ = -(K Z) := by
    have hz : fderiv ℝ (fun C : Cross => v C * (v C)ᴴ) B Z = 0 := by
      rw [funext hvstar, fderiv_const_apply, _root_.zero_apply]
    have hvc : DifferentiableAt ℝ (fun C => (v C)ᴴ) B :=
      (matrixConjTransposeCLM : Neg →L[ℝ] Neg).differentiableAt.comp B hv
    rw [fderiv_matrixMul_apply hv hvc, fderiv_matrixConjTranspose_apply hv] at hz
    change (fderiv ℝ v B Z * (v B)ᴴ)ᴴ = -(fderiv ℝ v B Z * (v B)ᴴ)
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    exact eq_neg_of_add_eq_zero_left hz
  have hform : (fun C => g * Q C) = fun C => Q (A C) * v C :=
    funext (signatureBoostAction_frame hg)
  have hnorm (Z : Cross) :
      (g * fderiv ℝ Q B Z) * (v B)ᴴ =
        fderiv ℝ Q (A B) (fderiv ℝ A B Z) + Q (A B) * K Z := by
    have h := congrArg (fun f : Cross → Frame => fderiv ℝ f B Z) hform
    have hQA : DifferentiableAt ℝ (fun C => Q (A C)) B := (hQ (A B)).comp B hA
    rw [fderiv_matrixMul_apply (differentiableAt_const _) (hQ B), fderiv_const_apply,
      _root_.zero_apply, Matrix.zero_mul, add_zero,
      fderiv_matrixMul_apply hQA hv] at h
    have hchain : fderiv ℝ (fun C => Q (A C)) B Z =
        fderiv ℝ Q (A B) (fderiv ℝ A B Z) :=
      congrArg (fun L : Cross →L[ℝ] Frame => L Z)
        ((hQ (A B)).hasFDerivAt.comp B hA.hasFDerivAt).fderiv
    rw [h, hchain, Matrix.add_mul, Matrix.mul_assoc _ _ (v B)ᴴ,
      Matrix.mul_assoc _ (v B) (v B)ᴴ, hvstar, Matrix.mul_one, add_comm]
  have huv : (v B)ᴴ * ((v B)ᴴ)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (signatureFrameUnitary_mem (hunit B))
  have hpair : frameTrace ((g * fderiv ℝ Q B U) * (v B)ᴴ)
      ((g * fderiv ℝ Q B V) * (v B)ᴴ) = signatureBoostTraceForm U V := by
    rw [frameTrace_right_mul huv, frameTrace_left_mul hg, frameTrace_fderiv_signatureBoostFrame]
  rw [hnorm, hnorm, frameTrace_add_vertical (signatureBoostFrame_gram (A B))
    (fderiv_signatureBoostFrame_tangent (A B) _) (fderiv_signatureBoostFrame_tangent (A B) _)
    (hK U) (hK V), frameTrace_fderiv_signatureBoostFrame] at hpair
  exact hpair

end

end Langlands.Shimura
