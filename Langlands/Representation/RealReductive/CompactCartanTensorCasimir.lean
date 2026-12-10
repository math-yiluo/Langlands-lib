import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.ComplexTraceCasimir
import Langlands.Representation.RealReductive.TensoringFunctor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The trace Casimir on a tensor product -/

noncomputable section

open scoped TensorProduct
open private regularTrace_dagger from
  Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

/-- In a basis orthonormal for the symmetrized involution trace form and adapted
to the Cartan decomposition, the Casimir for the ordinary trace form is twice
the signed sum of squares. -/
theorem traceCasimir_eq_two_smul_casimir_of_adapted {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra)) :
    (R.traceCasimir : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) =
      (2 : ℂ) • R.casimir Y sgn := by
  let b := Y.baseChange ℂ
  have hform (i j : Fin N) :
      (2 * sgn i) * R.lieAlgebraTraceForm (Y i) (Y j) = if j = i then 1 else 0 := by
    obtain ⟨hd, hs⟩ := R.dagger_eq_smul_of_adapted hsgn i
    have hβ : involutionInvariantForm R.dagger (Y i) (Y j) =
        2 * R.lieAlgebraTraceForm (Y i) (Y j) := by
      rw [involutionInvariantForm, ← R.dagger.apply_mul, regularTrace_dagger R,
        R.lieAlgebraTraceForm_apply, two_mul]
    have h := involutionTraceForm_eq_mul_invariantForm R.dagger hs hd (Y j)
    change R.lieTraceForm (Y i) (Y j) = _ at h
    rw [hY, hβ] at h
    rw [mul_assoc, mul_left_comm, ← h]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hdual : R.complexTraceForm.dualBasis R.complexTraceForm_nondegenerate b =
      fun i => ((2 * sgn i : ℝ) : ℂ) • b i := by
    apply (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).mpr
    intro i j
    simp only [map_smul, LinearMap.smul_apply, b, Module.Basis.baseChange_apply,
      R.complexTraceForm_tmul, mul_one, Algebra.smul_def]
    change ((2 * sgn i : ℝ) : ℂ) * (R.lieAlgebraTraceForm (Y i) (Y j) : ℂ) = _
    rw [← Complex.ofReal_mul, hform]
    split_ifs <;> norm_num
  rw [traceCasimir, Langlands.Algebra.LieCasimir.centralCasimir_eq_sum
    R.complexTraceForm R.complexTraceForm_nondegenerate R.complexTraceForm_invariant b]
  simp only [hdual, b, Module.Basis.baseChange_apply, casimir, map_smul, mul_smul_comm,
    Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The mixed tensor term of a signed sum of squares, with one derivative
acting on each factor. Its coefficient in the tensor Casimir is two. -/
def casimirMixedTensorAction {N : ℕ} (Y : Fin N → R.lieAlgebra) (sgn : Fin N → ℝ)
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F) : Module.End ℂ (V ⊗[ℂ] F) :=
  ∑ i, (sgn i : ℂ) • TensorProduct.map
    (dV ((1 : ℂ) ⊗ₜ[ℝ] Y i)) (dF ((1 : ℂ) ⊗ₜ[ℝ] Y i))

/-- Expanding the derivative of a tensor action gives the two single-factor
Casimirs and twice the mixed tensor term. -/
theorem lift_casimir_tensor_eq {N : ℕ} (Y : Fin N → R.lieAlgebra) (sgn : Fin N → ℝ)
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F) :
    UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (R.casimir Y sgn) =
      TensorProduct.map (UniversalEnvelopingAlgebra.lift ℂ dV (R.casimir Y sgn)) LinearMap.id +
      TensorProduct.map LinearMap.id (UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y sgn)) +
      (2 : ℂ) • R.casimirMixedTensorAction Y sgn dV dF := by
  apply TensorProduct.ext'
  intro v f
  simp only [R.lift_casimir, casimirMixedTensorAction, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply, Module.End.mul_apply,
    tensorLieAction_tmul, map_add, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, Finset.sum_add_distrib]
  rw [two_smul]
  abel

/-- In an adapted basis the difference of the full trace Casimir and its
compact summands is the sum of squares over the noncompact directions with
the ordinary trace-form normalization. -/
theorem traceCasimir_sub_compact_sum_eq {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra)) :
    (R.traceCasimir : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) -
        (2 : ℂ) • R.casimir Y (fun i => if sgn i = -1 then -1 else 0) =
      (2 : ℂ) • R.casimir Y (fun i => if sgn i = 1 then 1 else 0) := by
  rw [R.traceCasimir_eq_two_smul_casimir_of_adapted Y sgn hY hsgn, ← smul_sub]
  congr 1
  rw [casimir, casimir, casimir, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hsgn i with ⟨hi, _⟩ | ⟨hi, _⟩ <;> norm_num [hi]

end Langlands.RealReductive.RealReductiveGroup
