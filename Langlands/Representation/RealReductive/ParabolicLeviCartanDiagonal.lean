import Langlands.Algebra.RestrictScalarsTrace
import Langlands.Representation.RealReductive.ParabolicLeviCartanLie
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Diagonal regular coordinates for the complex Levi Cartan centralizer -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator
open Langlands.LinearLieGroup Langlands.Shimura NormedSpace

open private instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace Langlands.RealReductive

section ComplexTrace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

local notation "B" => ℂ ⊗[ℝ] A

private def complexLeftTrace : B →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ B).comp (Algebra.lmul ℂ B).toLinearMap

private theorem complex_trace_real (z : ℂ) : Algebra.trace ℝ ℂ z = 2 * z.re := by
  rw [Algebra.trace_eq_matrix_trace Complex.basisOneI]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul,
    Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, ← two_mul]

omit [FiniteDimensional ℝ A] in
private theorem conjBaseChange_smul (σ : AlgebraInvolution ℝ A) (z : ℂ) (x : B) :
    σ.conjBaseChange (z • x) = star z • σ.conjBaseChange x := by
  induction x using TensorProduct.inductionOn with
  | tmul w a =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, AlgebraInvolution.conjBaseChange_tmul,
      star_mul, mul_comm (star w) (star z)]
  | add x y hx hy =>
    simp only [smul_add, AlgebraInvolution.apply_add, hx, hy]

private def complexRegularTracePairing (σ : AlgebraInvolution ℝ A) (x y : B) : ℂ :=
  complexLeftTrace (σ.conjBaseChange x * y) + star (complexLeftTrace (σ.conjBaseChange y * x))

private theorem complexRegularTracePairing_self_re (σ : AlgebraInvolution ℝ A) (x : B) :
    (complexRegularTracePairing σ x x).re =
      LinearMap.trace ℝ B (LinearMap.mulLeft ℝ (σ.conjBaseChange x * x)) := by
  change _ = LinearMap.trace ℝ B ((Algebra.lmul ℂ B (σ.conjBaseChange x * x)).restrictScalars ℝ)
  rw [Langlands.Algebra.RestrictScalarsTrace.trace_restrictScalars, complex_trace_real]
  simp only [complexRegularTracePairing, Complex.add_re, Complex.star_def, Complex.conj_re,
    ← two_mul]
  rfl

@[instance_reducible]
private def complexRegularTraceCore (σ : AlgebraInvolution ℝ A) (hσ : σ.IsPositive) :
    InnerProductSpace.Core ℂ B where
  inner := complexRegularTracePairing σ
  conj_inner_symm x y := by
    change star (complexRegularTracePairing σ y x) = complexRegularTracePairing σ x y
    simp only [complexRegularTracePairing, star_add, star_star, add_comm]
  re_inner_nonneg x := by
    change 0 ≤ (complexRegularTracePairing σ x x).re
    rw [complexRegularTracePairing_self_re]
    by_cases hx : x = 0
    · simp [hx]
    · exact (hσ.conjBaseChange x hx).le
  add_left x y z := by
    simp only [complexRegularTracePairing, add_mul, mul_add, map_add, star_add]
    abel
  smul_left x y z := by
    change complexRegularTracePairing σ (z • x) y = star z * complexRegularTracePairing σ x y
    simp only [complexRegularTracePairing, conjBaseChange_smul, smul_mul_assoc, mul_smul_comm,
      map_smul, smul_eq_mul, star_mul, mul_add]
    ring
  definite x hx := by
    have hr := congrArg Complex.re hx
    change (complexRegularTracePairing σ x x).re = (0 : ℂ).re at hr
    rw [complexRegularTracePairing_self_re, Complex.zero_re] at hr
    by_contra hn
    exact (hσ.conjBaseChange x hn).ne' hr

end ComplexTrace

namespace ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "M₀" => P.zeroLevi.identityComponent
local notation "ι" => Fin (Module.finrank ℂ B)

set_option maxHeartbeats 800000 in
private theorem exists_complexLeviCartanBasis {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hT : (M₀).IsCompactCartan T) :
    ∃ b : Module.Basis ι ℂ B, ∀ x ∈ P.complexLeviCartanDirections T,
      ∀ i, ∃ c : ℂ, x * b i = c • b i := by
  classical
  let : InnerProductSpace.Core ℂ B := complexRegularTraceCore R.dagger R.dagger_isPositive
  let := (inferInstance : InnerProductSpace.Core ℂ B).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ B)
  let X := {x : B // x ∈ P.complexLeviCartanDirections T ∧ R.dagger.conjBaseChange x = x}
  let f (x : X) : Module.End ℂ B := Algebra.lmul ℂ B x
  have hs (x : X) : (f x).IsSymmetric := by
    intro a b
    change complexRegularTracePairing R.dagger ((x : B) * a) b =
      complexRegularTracePairing R.dagger a ((x : B) * b)
    simp only [complexRegularTracePairing, AlgebraInvolution.apply_mul, x.property.2, mul_assoc]
  have hc : Pairwise fun x y : X => Commute (f x) (f y) := fun x y _ =>
    (P.commute_of_mem_complexLeviCartanDirections hT.1 x.property.1 y.property.1).map
      (Algebra.lmul ℂ B)
  let W (χ : X → ℂ) : Submodule ℂ B := ⨅ x, (f x).eigenspace (χ x)
  have hW : DirectSum.IsInternal W := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    hs hc
  let bases (χ : X → ℂ) := Module.finBasis ℂ (W χ)
  let b₀ := hW.collectedBasis bases
  let := FiniteDimensional.fintypeBasisIndex b₀
  let e : (Σ χ : X → ℂ, Fin (Module.finrank ℂ (W χ))) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b₀])
  let b := b₀.reindex e
  refine ⟨b, fun x hx i => ?_⟩
  rw [← P.span_fixed_complexLeviCartanDirections hT] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    let a : X := ⟨x, hx⟩
    let j := e.symm i
    have hmem : b i ∈ W j.1 := by
      rw [show b i = b₀ j from Module.Basis.reindex_apply _ _ _]
      exact hW.collectedBasis_mem bases j
    have hi : b i ∈ (f a).eigenspace (j.1 a) :=
      (iInf_le (fun x => (f x).eigenspace (j.1 x)) a) hmem
    rw [Module.End.mem_eigenspace_iff] at hi
    exact ⟨j.1 a, hi⟩
  | zero => exact ⟨0, by rw [zero_mul, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [add_mul, ha, hb, add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨l, hl⟩ := hx
    exact ⟨a * l, by rw [smul_mul_assoc, hl, smul_smul]⟩

/-- A basis of joint eigenvectors for the left action of the complex Cartan directions. -/
def complexLeviCartanBasis {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hT : (M₀).IsCompactCartan T) : Module.Basis ι ℂ B :=
  (P.exists_complexLeviCartanBasis hT).choose

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instCompleteSpaceTensorProductRealComplex_langlands

private local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B

/-- In the joint eigenbasis, all elements of the Cartan centralizer of the complex Levi
act by diagonal matrices in the left regular representation. -/
theorem exists_diagonal_complexLeviCartanBasis {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T) {z : Bˣ}
    (hz : z ∈ P.complexLeviCartanCentralizer T) :
    ∃ p : ι → ℂ, Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) (z : B) =
      Matrix.diagonal p := by
  classical
  let b := P.complexLeviCartanBasis hT
  let f := Algebra.leftMulMatrix b
  obtain ⟨x, hx, rfl⟩ := P.exists_expUnit_eq_of_mem_complexLeviCartanCentralizer hR hT hz
  choose p hp using (P.exists_complexLeviCartanBasis hT).choose_spec x hx
  have hd : f x = Matrix.diagonal p := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    change b.repr (x * b j) i = _
    rw [show x * b j = p j • b j from hp j, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  refine ⟨exp p, ?_⟩
  change f (exp x) = _
  rw [map_exp f hf, hd]
  exact Matrix.exp_diagonal p

end ParabolicPair

end Langlands.RealReductive
