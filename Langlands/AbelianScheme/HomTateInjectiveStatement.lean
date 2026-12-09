import Langlands.GroupScheme.Reductive.Basic
import Langlands.AbelianScheme.Tate.AbelianPrimeAdic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Integral Hom comparison with Tate modules -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k]
variable (A B : AbelianScheme (Spec (CommRingCat.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Extension of the action of base-field homomorphisms on the integral Tate modules. -/
def homTateMap :
    ℤ_[ℓ] ⊗[ℤ] (A ⟶ B) →ₗ[ℤ_[ℓ]]
      (Tate.PrimeAdic.IntegralAt A ℓ (Langlands.GroupScheme.toAlgebraicClosure k) →ₗ[ℤ_[ℓ]]
        Tate.PrimeAdic.IntegralAt B ℓ (Langlands.GroupScheme.toAlgebraicClosure k)) :=
  let t := Over.mk (Langlands.GroupScheme.toAlgebraicClosure k)
  let F : (A ⟶ B) →+ (Tate.PrimeAdic.Integral A t ℓ →ₗ[ℤ_[ℓ]]
      Tate.PrimeAdic.Integral B t ℓ) :=
    { toFun := Tate.PrimeAdic.map t ℓ
      map_zero' := by
        have h := Tate.PrimeAdic.map_add t ℓ (0 : A ⟶ B) 0
        exact add_eq_left.mp (by simpa only [zero_add] using h.symm)
      map_add' := Tate.PrimeAdic.map_add t ℓ }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • F.toIntLinearMap
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }

/-- The canonical extension acts on a pure tensor by the given homomorphism
followed by scalar multiplication. -/
@[simp]
theorem homTateMap_tmul (a : ℤ_[ℓ]) (f : A ⟶ B) :
    homTateMap A B ℓ (a ⊗ₜ[ℤ] f) =
      a • Tate.PrimeAdic.map (Over.mk (Langlands.GroupScheme.toAlgebraicClosure k)) ℓ f :=
  rfl

/-- At a prime invertible in the base field, the integral comparison is an
injection with torsion-free cokernel. -/
def HomTateInjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] (A B : AbelianScheme (Spec (CommRingCat.of k)))
    (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
      Function.Injective (homTateMap A B ℓ) ∧
        Module.IsTorsionFree ℤ_[ℓ] (_ ⧸ LinearMap.range (homTateMap A B ℓ))

end Langlands.AbelianScheme

#print axioms Langlands.AbelianScheme.homTateMap_tmul
