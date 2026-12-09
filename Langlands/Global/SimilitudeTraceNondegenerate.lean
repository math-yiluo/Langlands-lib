import Langlands.Global.SimilitudeCongruenceLieLattice
import Langlands.Shimura.PEL.TraceSimilitudesBaseChange

/-! # Nondegeneracy of the traces in similitude covolumes -/

noncomputable section

open Module
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Algebra Langlands.Global

private theorem skew_eq_zero_of_trace_orthogonal {F A : Type*}
    [Field F] [CharZero F] [Ring A] [Algebra F A] (σ : AlgebraInvolution F A)
    (htrace : ∀ a, regularTrace F A (σ a) = regularTrace F A a)
    (hform : (regularTraceForm F A).Nondegenerate)
    {x : A} (hx : σ x = -x)
    (h : ∀ y, σ y = -y → regularTrace F A (x * y) = 0) : x = 0 := by
  apply hform.1 x
  intro y
  change regularTrace F A (x * y) = 0
  have hskew : σ (y - σ y) = -(y - σ y) := by
    rw [map_sub]
    change σ y - σ (σ y) = _
    rw [σ.apply_apply, neg_sub]
  have hneg := htrace (x * σ y)
  rw [σ.apply_mul, σ.apply_apply, hx, mul_neg, map_neg, regularTrace_mul_comm F A y x] at hneg
  have hz := h _ hskew
  rw [mul_sub, map_sub, ← hneg, sub_neg_eq_add, ← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- The rational similitude Lie algebra with the regular trace pairing from the algebra. -/
def lieAlgebraTraceForm (σ : AlgebraInvolution ℚ B) : LinearMap.BilinForm ℚ σ.lieAlgebra :=
  (regularTraceForm ℚ B).comp σ.lieAlgebra.subtype σ.lieAlgebra.subtype

/-- The regular trace pairing is nondegenerate on the rational similitude Lie algebra. -/
theorem lieAlgebraTraceForm_nondegenerate (σ : AlgebraInvolution ℚ B) :
    σ.lieAlgebraTraceForm.Nondegenerate := by
  have hleft : σ.lieAlgebraTraceForm.SeparatingLeft := by
    intro x hx
    have h1 : (1 : B) ∈ σ.lieAlgebra := by
      refine ⟨1 + 1, ?_⟩
      simpa only [σ.apply_one, _root_.map_one] using
        (_root_.map_add (algebraMap ℚ B) 1 1).symm
    have htr : regularTrace ℚ B (x : B) = 0 := by
      have h := hx ⟨1, h1⟩
      change regularTrace ℚ B ((x : B) * 1) = 0 at h
      rwa [mul_one] at h
    obtain ⟨q, hq⟩ := x.property
    change (x : B) + σ (x : B) = algebraMap ℚ B q at hq
    have hq' := congrArg (regularTrace ℚ B) hq
    rw [map_add, σ.regularTrace_apply_involution, htr, add_zero, _root_.Algebra.algebraMap_eq_smul_one,
      map_smul, smul_eq_mul, regularTrace_one] at hq'
    have hdim : (Module.finrank ℚ B : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := B)).ne'
    have hq0 := (mul_eq_zero.mp hq'.symm).resolve_right hdim
    rw [hq0, map_zero] at hq
    have hskew : σ (x : B) = -(x : B) := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hq)
    apply Subtype.ext
    exact skew_eq_zero_of_trace_orthogonal σ σ.regularTrace_apply_involution
      (regularTraceForm_nondegenerate ℚ B) hskew (fun y hy =>
        hx ⟨y, 0, by rw [hy, map_zero, add_neg_cancel]⟩)
  refine ⟨hleft, fun x hx => hleft x fun y => ?_⟩
  change regularTrace ℚ B ((x : B) * (y : B)) = 0
  rw [regularTrace_mul_comm]
  exact hx y

/-- A basis of a full order's congruence Lie lattice has nonzero trace Gram determinant. -/
theorem traceGramDet_congruenceLieLattice_ne_zero (σ : AlgebraInvolution ℚ B)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (σ.congruenceLieLattice Λ N)) :
    traceGramDet (fun i => (b i : B)) ≠ 0 := by
  let : Submodule.IsLattice ℚ (σ.congruenceLieLatticeInLie Λ N) :=
    σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let u := b.map (σ.congruenceLieLatticeEquiv Λ N).symm
  let v := u.extendOfIsLattice ℚ
  have h : LinearMap.BilinForm.toMatrix v σ.lieAlgebraTraceForm =
      Matrix.of (fun i j => regularTrace ℚ B ((b i : B) * (b j : B))) := by
    ext i j
    simp [v, u, lieAlgebraTraceForm]
  change (Matrix.of (fun i j => regularTrace ℚ B ((b i : B) * (b j : B)))).det ≠ 0
  rw [← h]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero v).mp
    σ.lieAlgebraTraceForm_nondegenerate

local notation "Bℝ" => ℝ ⊗[ℚ] B

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- The pairing used to normalize Haar density on the tangent space of the real slice. -/
def realSkewTraceForm (σ : AlgebraInvolution ℚ B) : LinearMap.BilinForm ℝ σ.realSkew :=
  (regularTraceForm ℝ Bℝ).comp σ.realSkew.subtype σ.realSkew.subtype

private theorem regularTraceForm_real_baseChange :
    regularTraceForm ℝ Bℝ = (regularTraceForm ℚ B).baseChange ℝ := by
  classical
  let b := (Module.finBasis ℚ B).baseChange ℝ
  apply (LinearMap.BilinForm.toMatrix b).injective
  ext i j
  simp only [b, LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply,
    regularTraceForm_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul,
    LinearMap.BilinForm.baseChange_tmul, ← _root_.Algebra.algebraMap_eq_smul_one]

private theorem regularTrace_real_involution (σ : AlgebraInvolution ℚ B) (x : Bℝ) :
    regularTrace ℝ Bℝ (σ.baseChange ℝ x) = regularTrace ℝ Bℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    have h (z : B) : regularTrace ℝ Bℝ (r ⊗ₜ[ℚ] z) =
        r * algebraMap ℚ ℝ (regularTrace ℚ B z) := by
      rw [← show r • ((1 : ℝ) ⊗ₜ[ℚ] z) = r ⊗ₜ[ℚ] z by simp [TensorProduct.smul_tmul'],
        map_smul, smul_eq_mul, regularTrace_one_tmul]
    rw [σ.baseChange_tmul, h, h, σ.regularTrace_apply_involution]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The regular trace pairing on the tangent space of the real slice is nondegenerate. -/
theorem realSkewTraceForm_nondegenerate (σ : AlgebraInvolution ℚ B) :
    σ.realSkewTraceForm.Nondegenerate := by
  have hform : (regularTraceForm ℝ Bℝ).Nondegenerate := by
    rw [regularTraceForm_real_baseChange]
    exact bilinForm_baseChange_nondegenerate _ (regularTraceForm_nondegenerate ℚ B)
  have hleft : σ.realSkewTraceForm.SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    exact skew_eq_zero_of_trace_orthogonal (σ.baseChange ℝ) σ.regularTrace_real_involution
      hform x.property (fun y hy => hx ⟨y, hy⟩)
  refine ⟨hleft, fun x hx => hleft x fun y => ?_⟩
  change regularTrace ℝ Bℝ ((x : Bℝ) * (y : Bℝ)) = 0
  rw [regularTrace_mul_comm]
  exact hx y

end Langlands.Shimura.AlgebraInvolution
