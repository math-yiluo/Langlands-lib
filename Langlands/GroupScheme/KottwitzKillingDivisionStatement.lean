import Langlands.GroupScheme.KottwitzTraceReductionStatement
import Mathlib.Algebra.Lie.Killing

/-! # Killing forms on corresponding special linear and division factors -/

noncomputable section
open scoped TensorProduct
open Module
universe u
namespace Langlands.GroupScheme
open CentralSimple

/-- A split special linear subalgebra and a division trace-zero space identified
by a center-preserving algebra splitting and an ambient Lie isomorphism give
one transferred trace-zero pair of the prescribed index. -/
def KottwitzKillingDivisionStatement : Prop :=
  ∀ {K E V D L A C : Type u} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E]
    [FiniteDimensional K E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module K V] [IsScalarTower K E V] [DivisionRing D] [Algebra E D] [FiniteDimensional E D]
    [Algebra.IsCentral E D] [Algebra K D] [IsScalarTower K E D] [Field L] [Algebra K L]
    [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    [LieRing C] [LieAlgebra K C] [FiniteDimensional K C],
    finrank E V = reducedDegree E D → 1 < finrank E V →
    let S := LinearMap.ker (LinearMap.trace E V)
    let T := LinearMap.ker (reducedTraceLinear E D)
    ∀ (i : S →ₗ[K] A) (j : T →ₗ[K] C), Function.Injective i →
      (∀ x y z : S, z.val = x.val * y.val - y.val * x.val → i z = ⁅i x, i y⁆) →
      ∀ (e : L ⊗[K] D ≃ₐ[L] L ⊗[K] End E V) (F : L ⊗[K] C ≃ₗ⁅L⁆ L ⊗[K] A),
      (∀ a : E, e (1 ⊗ₜ[K] algebraMap E D a) = 1 ⊗ₜ[K] algebraMap E (End E V) a) →
      (∀ x : T, ∃ z : L ⊗[K] S,
        (S.subtype.restrictScalars K).baseChange L z = e (1 ⊗ₜ[K] x.val) ∧
        i.baseChange L z = F (1 ⊗ₜ[K] j x)) →
      KottwitzHilbert.TraceDecomposition (reducedDegree E D - 1)
        (fun x : S => killingForm K A (i x) (i x)) (fun y : T => killingForm K C (j y) (j y))

end Langlands.GroupScheme
