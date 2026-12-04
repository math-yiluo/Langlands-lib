import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Central simple algebras over a totally complex field split at infinity

For a totally complex number field `E` and a central simple `E`-algebra `A` of dimension `n²`,
the `E_∞`-algebra `E_∞ ⊗[E] A`, with `E_∞ = InfiniteAdeleRing E`, is isomorphic to the matrix
algebra `M_n(E_∞)` (`nonempty_infiniteAdeleRing_tensor_equiv_matrix`).
-/

noncomputable section

set_option autoImplicit false

open NumberField
open scoped TensorProduct

namespace Langlands.Global.InfiniteAdeleMatrixChart

variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
  (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A] [Algebra.IsCentral E A]
  [IsSimpleRing A]

omit [NumberField E] in
/-- The completion of a totally complex field at an infinite place is algebraically closed. -/
theorem isAlgClosed_completion (v : InfinitePlace E) : IsAlgClosed v.Completion := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
  exact ⟨fun f => Polynomial.Splits.of_splits_map e.toRingHom (IsAlgClosed.splits _)
    (fun x _ => e.surjective x)⟩

omit [NumberField E] in
/-- At every infinite place, `E_v ⊗[E] A` is a matrix algebra of size `n` when `dim A = n²`. -/
theorem nonempty_completion_tensor_equiv_matrix (n : ℕ) (hn : Module.finrank E A = n ^ 2)
    (v : InfinitePlace E) :
    Nonempty (v.Completion ⊗[E] A ≃ₐ[v.Completion] Matrix (Fin n) (Fin n) v.Completion) := by
  have := isAlgClosed_completion E v
  obtain ⟨e⟩ := CentralSimple.exists_matrix_chart_reducedDegree E A v.Completion
  have hd : CentralSimple.reducedDegree E A = n := by
    have h := CentralSimple.finrank_eq_reducedDegree_mul_self E A
    rw [hn, sq] at h
    exact Nat.mul_self_inj.mp h.symm
  rw [hd] at e
  exact ⟨e⟩

/-- The `E`-algebra isomorphism `E_∞ ⊗[E] A ≃ M_n(E_∞)` assembled from charts at the infinite
places. -/
def tensorEquivMatrixOfCharts (n : ℕ)
    (e : ∀ v : InfinitePlace E,
      v.Completion ⊗[E] A ≃ₐ[v.Completion] Matrix (Fin n) (Fin n) v.Completion) :
    (∀ v : InfinitePlace E, v.Completion) ⊗[E] A ≃ₐ[E]
      Matrix (Fin n) (Fin n) (∀ v : InfinitePlace E, v.Completion) := by
  classical
  exact (Algebra.TensorProduct.comm E _ A).trans
    ((Algebra.TensorProduct.piRight E E A fun v : InfinitePlace E => v.Completion).trans
      ((AlgEquiv.piCongrRight fun v => (Algebra.TensorProduct.comm E A v.Completion).trans
        ((e v).restrictScalars E)).trans (Matrix.piAlgEquiv E).symm))

omit [IsTotallyComplex E] [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A] in
theorem tensorEquivMatrixOfCharts_tmul_one (n : ℕ)
    (e : ∀ v : InfinitePlace E,
      v.Completion ⊗[E] A ≃ₐ[v.Completion] Matrix (Fin n) (Fin n) v.Completion)
    (c : ∀ v : InfinitePlace E, v.Completion) :
    tensorEquivMatrixOfCharts E A n e (c ⊗ₜ 1) =
      algebraMap (∀ v : InfinitePlace E, v.Completion)
        (Matrix (Fin n) (Fin n) (∀ v : InfinitePlace E, v.Completion)) c := by
  classical
  apply (Matrix.piAlgEquiv E).injective
  funext v
  simp only [tensorEquivMatrixOfCharts, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.piRight_tmul, AlgEquiv.piCongrRight_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply]
  have h1 : (c v ⊗ₜ[E] (1 : A) : v.Completion ⊗[E] A) =
      algebraMap v.Completion (v.Completion ⊗[E] A) (c v) := rfl
  rw [h1, AlgEquiv.commutes]
  funext i j
  rw [Matrix.piAlgEquiv_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs <;> rfl

/-- For a totally complex number field `E` and a central simple `E`-algebra `A` of dimension `n²`,
`E_∞ ⊗[E] A` and `M_n(E_∞)` are isomorphic as `E_∞`-algebras. -/
theorem nonempty_infiniteAdeleRing_tensor_equiv_matrix (n : ℕ)
    (hn : Module.finrank E A = n ^ 2) :
    Nonempty (InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E)) := by
  let e := fun v => Classical.choice (nonempty_completion_tensor_equiv_matrix E A n hn v)
  let φ := tensorEquivMatrixOfCharts E A n e
  refine ⟨AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) fun c => ?_⟩
  exact tensorEquivMatrixOfCharts_tmul_one E A n e c

end Langlands.Global.InfiniteAdeleMatrixChart
