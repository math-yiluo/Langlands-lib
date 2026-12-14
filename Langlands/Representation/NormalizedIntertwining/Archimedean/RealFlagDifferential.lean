import Langlands.Representation.NormalizedIntertwining.Archimedean.RealFlagProjection
import Langlands.Representation.GLHighestWeight.DeterminantTwistDerivative
import Langlands.Representation.RealReductive.CompactLieTraceCasimir
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # The differential of a product of block determinants in the real paired basis -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open Langlands.Representation.GLHighestWeight
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (B : BlockShape n) (c : Fin B.length → ℂ) (z : Fin B.length → ℤ)
  (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
local notation "R" => glReal n
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "G" => realTranslationMatrix σ hσ
local notation "A" => blockPairedBasisUnit σ hσ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" => Matrix (Fin n) (Fin n) ℝ

/-- The nonintegral remainder is invariant under the pairing. -/
def RealFlagIntegral : Prop :=
  ∀ i, c (blockIndex B (σ i)) - z (blockIndex B (σ i)) = c (blockIndex B i) - z (blockIndex B i)

/-- This product is a character on the compact Levi preserving the blocks. -/
def realFlagDet (g : Langlands.GeneralLinear n ℝ) : ℂ :=
  ∏ a, ((G g : Mat).submatrix (B.index a) (B.index a)).det ^ z a

open scoped Matrix.Norms.Elementwise in
theorem realTranslationMatrix_tangent (γ : ℝ → (R).maximalCompact) (X : (R).complexLieAlgebra)
    (h : (R).IsPairTangent γ X) (i j : Fin n) :
    HasDerivAt (fun t => (G (γ t) : Mat) i j) (E X i j) 0 := by
  obtain ⟨_,Y,rfl,hY⟩ := h
  have hy : HasDerivAt (fun t => ((γ t).val : MatR)) (Y.val : MatR) 0 := by
    simpa only [glReal.toUnits_apply] using hY
  let f : MatR →ₗ[ℝ] ℂ :=
    { toFun := fun M => ((↑(A⁻¹) : Mat) * M.map Complex.ofReal * (A : Mat)) i j
      map_add' := by
        intro M N
        rw [show (M+N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal by ext; simp,
          mul_add, add_mul, Matrix.add_apply]
      map_smul' := by
        intro r M
        rw [show (r • M).map Complex.ofReal = (r : ℂ) • M.map Complex.ofReal by ext; simp,
          mul_smul_comm, smul_mul_assoc, Matrix.smul_apply]
        rfl }
  rw [glRealPairedLieMatrix_tmul,one_smul]
  have hf := f.toContinuousLinearMap.hasFDerivAt (x := ((γ 0).val : MatR))
  exact hf.comp_hasDerivAt (0 : ℝ) hy

theorem realFlagTrace_tangent (hc : RealFlagIntegral B c z σ) (γ : ℝ → (R).maximalCompact)
    (X : (R).complexLieAlgebra) (h : (R).IsPairTangent γ X) :
    realFlagTrace B c σ hσ X = realFlagTrace B (fun a => z a) σ hσ X := by
  have hK := (R).harishChandraPair_isCompatible.tangent_mem_kAlgebra γ X h
  have hθ : (R).lieCartan.baseChange ℂ X = X := (R).mem_kAlgebra_iff_complexLieCartan.mp hK
  have hM := glRealPairedLieMatrix_cartan σ hσ X
  rw [hθ] at hM
  have hdiag (i : Fin n) : E X (σ i) (σ i) = -E X i i := by
    have h' : E X i i = -E X (σ i) (σ i) := congrArg (fun M => M i i) hM
    rw [h',neg_neg]
  let f := fun i => (c (blockIndex B i) - z (blockIndex B i)) * E X i i
  have he : (∑ i, f i) = -(∑ i, f i) := by
    conv_lhs => rw [← Equiv.sum_comp σ f]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [f,hc i,hdiag i,mul_neg]
  have hz : (∑ i, f i) = 0 := by linear_combination he / 2
  simpa only [f,sub_mul,Finset.sum_sub_distrib,sub_eq_zero,realFlagTrace] using hz

private theorem trace_sum (X : (R).complexLieAlgebra) :
    realFlagTrace B c σ hσ X =
      ∑ a, c a * ((E X).submatrix (B.index a) (B.index a)).trace := by
  unfold realFlagTrace
  rw [← Equiv.sum_comp B.indexEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c (blockIndex B (B.index a i)) * _ = _
  rw [blockIndex_index]
  rfl

/-- Compatibility of the compact determinant powers with the weighted trace
along every compact tangent of the ambient real group. -/
def RealFlagDifferentialStatement : Prop :=
  RealFlagIntegral B c z σ → ∀ (γ : ℝ → (R).maximalCompact) (X : (R).complexLieAlgebra),
    (R).IsPairTangent γ X → HasDerivAt (fun t => realFlagDet B z σ hσ (γ t)) (realFlagTrace B c σ hσ X) 0

theorem realFlagDifferential : RealFlagDifferentialStatement B c z σ hσ := by
  intro hc γ X h
  let D := fun (t : ℝ) (a : Fin B.length) => (G (γ t) : Mat).submatrix (B.index a) (B.index a)
  let Y := fun (a : Fin B.length) => (E X).submatrix (B.index a) (B.index a)
  have h0 (a) : D 0 a = 1 := by
    ext i j
    simp [D,h.1,Matrix.one_apply,(B.index a).injective.eq_iff]
  have hd (a) : HasDerivAt (fun t => (D t a).det) (Y a).trace 0 :=
    hasDerivAt_det_of_eq_one (h0 a) (fun i j => realTranslationMatrix_tangent σ hσ γ X h _ _)
  have hp (a) : HasDerivAt (fun t => (D t a).det ^ z a) ((z a : ℂ) * (Y a).trace) 0 := by
    have hv := (hasDerivAt_zpow (z a) (D 0 a).det (Or.inl (by simp [h0]))).comp 0 (hd a)
    simpa [h0,Function.comp_def] using hv
  rw [realFlagTrace_tangent B c z σ hσ hc γ X h, trace_sum]
  have ht := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun a t => (D t a).det ^ z a)
    (fun a _ => hp a)
  simpa only [h0,Matrix.det_one,one_zpow,Finset.prod_const_one,one_smul] using! ht

#check RealFlagDifferentialStatement
end Langlands.NormalizedIntertwining.Archimedean
