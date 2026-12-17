import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Determinants for a commuting finite part and a topologically unipotent part -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Filter Topology
universe u v w

/-- Determinant on the quotient by the kernel, including the case of a nonsemisimple zero. -/
def detModuloKernel {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (A : Module.End F V) : F :=
  LinearMap.det (A.ker.mapQ A.ker A (by
    intro x hx
    change A x ∈ A.ker
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _))

/-- `T` has prime-to-`p` order, and `U` is topologically unipotent. On the fixed
space of `T`, the restriction of `U` is the convergent exponential of `A`.
The convergence tests use scalar coordinates, also allowing extension of scalars. -/
def JordanDeterminantStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [IsUltrametricDist F] {p : ℕ}, p.Prime → ‖(p : F)‖ < 1 →
    ∀ {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {W : Type w} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (T U : Module.End F V) (i : W →ₗ[F] V) (A B : Module.End F W),
      (∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ T ^ m = 1) → Commute T U →
      Function.Injective i → LinearMap.range i = LinearMap.ker (1 - T) →
      (∀ x, U (i x) = i (B x)) →
      (∀ (E : Type u) [NormedField E] [NormedAlgebra F E] (x : V) (l : V →ₗ[F] E),
        Tendsto (fun n : ℕ => l ((U ^ (p ^ n)) x)) atTop (𝓝 (l x))) →
      (∀ (E : Type u) [NormedField E] [NormedAlgebra F E] (x : W) (l : W →ₗ[F] E),
        HasSum (fun n : ℕ => l ((A ^ n) x) / (n.factorial : E)) (l (B x))) →
      LinearMap.ker (1 - U * T) = A.ker.map i ∧
      ‖detModuloKernel (1 - U * T)‖ = ‖detModuloKernel A‖

end Langlands.Endoscopy.Weighted
