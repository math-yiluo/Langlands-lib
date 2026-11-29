import Langlands.Algebra.CentralSimpleTensor
import Langlands.Algebra.CentralSimple.SeparablyClosedSplitting
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Matrix charts of central simple algebras at complex places -/

noncomputable section

universe u

namespace Langlands.JacquetLanglands

open NumberField Langlands.Brauer Langlands.CentralSimple
open scoped TensorProduct

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]

/-- Over the infinite adele ring of a totally complex number field, a central
simple algebra of degree `n` is a full matrix algebra of size `n`. -/
theorem nonempty_infiniteAdeleMatrixChart (A : CSA.{u, u} K) {n : ℕ}
    (hdim : Module.finrank K A = n ^ 2) :
    Nonempty (InfiniteAdeleRing K ⊗[K] A ≃ₐ[InfiniteAdeleRing K]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) := by
  classical
  have charts (v : InfinitePlace K) :
      Nonempty (v.Completion ⊗[K] A ≃ₐ[v.Completion]
        Matrix (Fin n) (Fin n) v.Completion) := by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex v)
    let : IsAlgClosed v.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
      e.toRingHom (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
    let C := baseChange v.Completion A
    let : IsSimpleRing (v.Completion ⊗[K] A) := inferInstanceAs (IsSimpleRing C)
    let : Algebra.IsCentral v.Completion (v.Completion ⊗[K] A) :=
      inferInstanceAs (Algebra.IsCentral v.Completion C)
    have h : Module.finrank v.Completion (v.Completion ⊗[K] A) = n * n := by
      rw [Module.finrank_baseChange, hdim, pow_two]
    have hsize : Nat.sqrt (Module.finrank v.Completion (v.Completion ⊗[K] A)) = n := by
      rw [h, Nat.sqrt_eq]
    exact ⟨(sepClosedChart v.Completion (v.Completion ⊗[K] A)).trans
      (Matrix.reindexAlgEquiv v.Completion v.Completion (finCongr hsize))⟩
  let f (v : InfinitePlace K) := (charts v).some
  let R := InfiniteAdeleRing K
  let e₀ := (Algebra.TensorProduct.comm K R A).trans
    (Algebra.TensorProduct.piRight K K A (fun v : InfinitePlace K => v.Completion))
  let e₁ := AlgEquiv.piCongrRight fun v : InfinitePlace K =>
    ((Algebra.TensorProduct.comm K A v.Completion).trans ((f v).restrictScalars K))
  let e₂ := (Matrix.piAlgEquiv (n := Fin n) (β := fun v : InfinitePlace K =>
    v.Completion) K).symm
  refine ⟨AlgEquiv.ofRingEquiv (f := ((e₀.trans e₁).trans e₂).toRingEquiv) ?_⟩
  intro x
  have h (v : InfinitePlace K) :
      f v (x v ⊗ₜ[K] (1 : A)) =
        algebraMap v.Completion (Matrix (Fin n) (Fin n) v.Completion) (x v) :=
    (f v).commutes (x v)
  apply (Matrix.piAlgEquiv (n := Fin n) (β := fun v : InfinitePlace K =>
    v.Completion) K).injective
  funext v
  change f v (x v ⊗ₜ[K] (1 : A)) = _
  rw [h v]
  apply Matrix.ext
  intro i j
  change algebraMap v.Completion (Matrix (Fin n) (Fin n) v.Completion) (x v) i j =
    (algebraMap R (Matrix (Fin n) (Fin n) R) x i j) v
  simp only [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self]
  split_ifs <;> rfl

end Langlands.JacquetLanglands
