import Langlands.Algebra.CentralSimpleReducedTrace
import Langlands.Algebra.ReducedNorm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # First-order formula for the reduced norm -/

noncomputable section

namespace Langlands.CentralSimple

open Langlands.ReducedNorm
open scoped TensorProduct

universe u uL uR uS

variable (K A : Type u) [Field K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- The extension of the reduced trace to a commutative coefficient algebra. -/
def reducedTraceBaseChange (R : Type uR) [CommRing R] [Algebra K R] :
    R ⊗[K] A →ₗ[R] R :=
  (Algebra.TensorProduct.rid K R R).toLinearMap ∘ₗ (reducedTraceLinear K A).baseChange R

@[simp]
theorem reducedTraceBaseChange_tmul {R : Type uR} [CommRing R] [Algebra K R] (r : R) (a : A) :
    reducedTraceBaseChange K A R (r ⊗ₜ[K] a) = r * algebraMap K R (reducedTraceLinear K A a) := by
  simp [reducedTraceBaseChange, Algebra.smul_def, mul_comm]

/-- The extended reduced trace commutes with coefficient-algebra maps. -/
theorem reducedTraceBaseChange_naturality
    {R : Type uR} [CommRing R] [Algebra K R] {S : Type uS} [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (x : R ⊗[K] A) :
    reducedTraceBaseChange K A S (Algebra.TensorProduct.map f (AlgHom.id K A) x) =
      f (reducedTraceBaseChange K A R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- In the extended splitting chart, the reduced trace becomes the matrix trace. -/
theorem trace_splittingMap
    {L : Type uL} [Field L] [Algebra K L]
    (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin (reducedDegree K A)) (Fin (reducedDegree K A)) L)
    {R : Type uR} [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] (x : R ⊗[K] A) :
    (splittingMap e R x).trace = reducedTraceBaseChange K A R x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
      rw [splittingMap_tmul, Matrix.trace_smul, ← AddMonoidHom.map_trace,
        ← algebraMap_reducedTraceLinear K A e, ← IsScalarTower.algebraMap_apply,
        reducedTraceBaseChange_tmul, smul_eq_mul]
  | add x y hx hy => simp only [map_add, Matrix.trace_add, hx, hy]

/-- On a square-zero increment at the identity, the reduced norm has linear term the
reduced trace. -/
theorem reducedNorm_one_add_smul_of_sq_zero
    {R : Type uR} [CommRing R] [Algebra K R] {t : R} (ht : t * t = 0) (x : R ⊗[K] A) :
    reducedNorm K A R (1 + t • x) = 1 + t * reducedTraceBaseChange K A R x := by
  let L := finiteGaloisSplittingField K A
  let S := L ⊗[K] R
  let f : R →ₐ[K] S := Algebra.TensorProduct.includeRight
  let g := Algebra.TensorProduct.map f (AlgHom.id K A)
  let e := finiteGaloisSplittingChart K A
  have hg (r : R) : g (algebraMap R (R ⊗[K] A) r) = algebraMap S (S ⊗[K] A) (f r) := by
    change g (r ⊗ₜ[K] (1 : A)) = f r ⊗ₜ[K] (1 : A)
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  have hchange : g (1 + t • x) = 1 + f t • g x := by
    simp only [map_add, map_one, Algebra.smul_def, map_mul, hg]
  have hft : f t ^ 2 = 0 := by rw [← map_pow, pow_two, ht, map_zero]
  apply Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective
  change f (reducedNorm K A R (1 + t • x)) = f (1 + t * reducedTraceBaseChange K A R x)
  rw [← reducedNorm_naturality, show Algebra.TensorProduct.map f (AlgHom.id K A)
      (1 + t • x) = _ from hchange, reducedNorm_eq_det K A e S,
    map_add, map_one, map_smul, Matrix.det_one_add_smul, hft, mul_zero, add_zero,
    trace_splittingMap, reducedTraceBaseChange_naturality, map_add, map_one, map_mul, mul_comm]

end Langlands.CentralSimple
