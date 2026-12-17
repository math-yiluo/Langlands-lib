import Langlands.Global.HermitianSplitLie
import Langlands.Global.HermitianLineBall
import Langlands.Global.SimilitudeRealSplitTraceForm

/-! # The trace determinant of the split order in real skew coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.Algebra Module
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] {σ τ : AlgebraInvolution ℚ B}
    {Λ : Subring B} {M N m : ℕ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "L" => frameSkewLattice σ Λ

/-- Real skew coordinates induced by an integral basis of the original skew lattice. -/
def frameRealSkewBasis (hΛ : σ.IsStableOrder Λ) (b : Basis (Fin m) ℤ L) :
    Basis (Fin m) ℝ σ.realSkew := by
  let : Submodule.IsLattice ℚ L := frameSkewLattice_isLattice hΛ
  exact ((((b.extendOfIsLattice ℚ).baseChange ℝ).map
    (Submodule.toBaseChange.toLinearEquiv ℝ σ.rationalSkew)).map
    (LinearEquiv.ofEq _ _ σ.rationalSkew_baseChange_real))

theorem frameRealSkewBasis_apply (hΛ : σ.IsStableOrder Λ) (b : Basis (Fin m) ℤ L) (i : Fin m) :
    (frameRealSkewBasis hΛ b i : A) = j ((b i).val : B) := by
  let : Submodule.IsLattice ℚ L := frameSkewLattice_isLattice hΛ
  simp only [frameRealSkewBasis,Basis.map_apply,Basis.baseChange_apply,
    Basis.extendOfIsLattice_apply,Submodule.toBaseChange.toLinearEquiv_apply]
  rfl

variable [Module.Finite ℚ B] [IsSimpleRing B]

private theorem trace_zero_of_skew {x : B} (hx : τ x = -x) : regularTrace ℚ B x = 0 := by
  have h := τ.regularTrace_apply_involution x
  rw [hx,map_neg] at h
  linarith

private theorem real_trace_mul (x y : B) :
    algebraMap ℚ ℝ (regularTrace ℚ B (x*y)) = regularTrace ℝ A (j x * j y) := by
  rw [← _root_.map_mul]
  exact (regularTrace_one_tmul (S := ℝ) (x*y)).symm

private theorem scalar_skew_det (v : Unit ⊕ Fin m → B)
    (β : Basis (Fin m) ℝ τ.realSkew)
    (hv : ∀ i, v (.inl i) = N • (1:B)) (hw : ∀ i, τ (v (.inr i)) = -v (.inr i))
    (he : ∀ i, j (v (.inr i)) = ((N:ℝ)*M) • (β i : A)) :
    algebraMap ℚ ℝ (traceGramDet v) =
      ((N : ℝ)^2 * finrank ℚ B) * (((N:ℝ)*M)^2)^m *
        (τ.realSkewTraceForm.toMatrix β).det := by
  let G := Matrix.of fun i k => regularTrace ℚ B (v i * v k)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (N : ℝ)^2 * finrank ℚ B
  have hf : (algebraMap ℚ ℝ).mapMatrix G = Matrix.fromBlocks D 0 0
      ((((N:ℝ)*M)^2) • τ.realSkewTraceForm.toMatrix β) := by
    ext i k
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,G,Matrix.of_apply]
    rcases i with i|i <;> rcases k with k|k
    · rw [Matrix.fromBlocks_apply₁₁,hv,smul_mul_assoc,one_mul]
      simp only [map_nsmul,regularTrace_one,map_natCast]
      simp only [D,Matrix.of_apply,nsmul_eq_mul,pow_two,mul_assoc]
    · rw [Matrix.fromBlocks_apply₁₂,hv,smul_mul_assoc,one_mul,map_nsmul,
        trace_zero_of_skew (hw k),smul_zero,map_zero,Matrix.zero_apply]
    · rw [Matrix.fromBlocks_apply₂₁,hv,mul_smul_comm,mul_one,map_nsmul,
        trace_zero_of_skew (hw i),smul_zero,map_zero,Matrix.zero_apply]
    · rw [Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,LinearMap.BilinForm.toMatrix_apply,
        real_trace_mul,he,he]
      change regularTrace ℝ A (_ * _) = _ • regularTrace ℝ A ((β i : A) * (β k : A))
      rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_smul,pow_two]
  change algebraMap ℚ ℝ G.det = _
  rw [RingHom.map_det,hf,Matrix.det_fromBlocks_zero₁₂,Matrix.det_unique,Matrix.det_smul,
    Fintype.card_fin,← mul_assoc]
  rfl

variable {a : rationalLevels σ} (ha : IsUnit (a : B)) (hΛ : σ.IsStableOrder Λ)
    (h : IsEvenFrameLattice τ (weightedFrameLattice (a:B) Λ M))
    (ht : IsFrameAdjoint σ (a:B) τ) (hm : 0 < M) (hΓ : τ.IsStableOrder h.order)
    (hn : N ≠ 0) (b : Basis (Fin m) ℤ (frameSkewLattice σ Λ))
local notation "haR" => ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)

omit [Module.Finite ℚ B] [IsSimpleRing B] in
include ht in
theorem IsFrameAdjoint.lineTwist : IsFrameLineTwist σ a τ := (ht.baseChange ℝ).adjoint

namespace IsEvenFrameLattice

/-- The scalar basis vector followed by the weighted integral skew basis. -/
def lieBasis (ha : IsUnit (a : B))
    (h : IsEvenFrameLattice τ (weightedFrameLattice (a:B) Λ M))
    (ht : IsFrameAdjoint σ (a:B) τ) (hm : 0 < M) (hΓ : τ.IsStableOrder h.order)
    (hn : N ≠ 0) (b : Basis (Fin m) ℤ L) :
    Basis (Unit ⊕ Fin m) ℤ (τ.congruenceLieLattice h.order N) :=
  ((Basis.singleton Unit ℤ).prod b).map
    (lieEquiv (a := ha.unit) h ht (sub_eq_zero.mp a.property) hm hΓ hn)


theorem lieBasis_scalar (i : Unit) : (lieBasis (a := a) ha h ht hm hΓ hn b (Sum.inl i)).val = N • (1 : B) := by
  let s := Basis.singleton Unit ℤ
  change N • ((((s.prod b) (.inl i)).1 : B) + weightedFrameSkew ha.unit M
    ((s.prod b) (.inl i)).2) = _
  rw [s.prod_apply_inl_fst,s.prod_apply_inl_snd]
  simp [s,weightedFrameSkew]

theorem lieBasis_skew (i : Fin m) : (lieBasis (a := a) ha h ht hm hΓ hn b (Sum.inr i)).val = N • weightedFrameSkew ha.unit M (b i) := by
  let s := Basis.singleton Unit ℤ
  change N • ((((s.prod b) (.inr i)).1 : B) + weightedFrameSkew ha.unit M
    ((s.prod b) (.inr i)).2) = _
  rw [s.prod_apply_inr_fst,s.prod_apply_inr_snd,Int.cast_zero,zero_add]

private theorem lieBasis_skew_real (i : Fin m) :
    j (lieBasis (a := a) ha h ht hm hΓ hn b (Sum.inr i)).val = ((N:ℝ)*M) •
      ((IsFrameAdjoint.lineTwist (a := a) ht).lineBasis (haR) (frameRealSkewBasis hΛ b) i : A) := by
  have hs : realLevel σ a *
      ((IsFrameAdjoint.lineTwist (a := a) ht).lineBasis (haR) (frameRealSkewBasis hΛ b) i : A) =
        (frameRealSkewBasis hΛ b i : A) := by
    change realLevel σ a * ((↑(haR).unit⁻¹ : A) * (frameRealSkewBasis hΛ b i : A)) = _
    rw [← mul_assoc,show realLevel σ a * (↑(haR).unit⁻¹ : A) = 1 from (haR).unit.mul_inv,one_mul]
  apply (haR).mul_left_cancel
  rw [lieBasis_skew,map_nsmul,mul_smul_comm,mul_smul_comm]
  erw [← _root_.map_mul, mul_weightedFrameSkew ha.unit,map_nsmul]
  erw [hs,frameRealSkewBasis_apply,mul_smul,Nat.cast_smul_eq_nsmul ℝ,Nat.cast_smul_eq_nsmul ℝ]

/-- The common scalar and level factor times the real trace determinant of the line. -/
theorem lieBasis_det :
    algebraMap ℚ ℝ (traceGramDet (fun i => (lieBasis (a := a) ha h ht hm hΓ hn b i).val)) =
      ((N : ℝ)^2 * finrank ℚ B) * (((N:ℝ)*M)^2)^m *
        (τ.realSkewTraceForm.toMatrix ((IsFrameAdjoint.lineTwist (a := a) ht).lineBasis (haR) (frameRealSkewBasis hΛ b))).det := by
  refine scalar_skew_det _ _ (lieBasis_scalar (a := a) ha h ht hm hΓ hn b) ?_
    (lieBasis_skew_real (a := a) ha hΛ h ht hm hΓ hn b)
  intro i
  rw [lieBasis_skew,← smul_neg,← adjoint_weightedFrameSkew (a := ha.unit) ht
    (sub_eq_zero.mp a.property) hm.ne',map_nsmul]

include hm ha hΓ hn in
/-- The absolute comparison holds for any integral basis of the same lattice. -/
theorem abs_traceGramDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Basis ι ℤ (τ.congruenceLieLattice h.order N)) :
    |((traceGramDet (fun i => (c i : B)) : ℚ) : ℝ)| =
      ((N : ℝ)^2 * finrank ℚ B) * (((N:ℝ)*M)^2)^m *
        |(τ.realSkewTraceForm.toMatrix
          ((IsFrameAdjoint.lineTwist (a := a) ht).lineBasis (haR) (frameRealSkewBasis hΛ b))).det| := by
  let : Submodule.IsLattice ℚ (τ.congruenceLieLatticeInLie h.order N) :=
    τ.congruenceLieLatticeInLie_isLattice h.order hΓ.fg hΓ.span hn
  have hd := τ.abs_traceGramDet_eq_relIndex_sq h.order h.order N le_rfl c
    (lieBasis (a := a) ha h ht hm hΓ hn b)
  rw [AddSubgroup.relIndex_self,Nat.cast_one,one_pow,one_mul] at hd
  have hdet := lieBasis_det (a := a) ha hΛ h ht hm hΓ hn b
  rw [← Rat.cast_abs,hd,Rat.cast_abs]
  change |algebraMap ℚ ℝ (traceGramDet (fun i => (lieBasis (a := a) ha h ht hm hΓ hn b i).val))| = _
  rw [hdet,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ)^2 * finrank ℚ B) *
    (((N:ℝ)*M)^2)^m)]

end IsEvenFrameLattice
end Langlands.Global.WeilSiegel
