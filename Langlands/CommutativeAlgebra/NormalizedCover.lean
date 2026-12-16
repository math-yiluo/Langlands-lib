import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Normalization of a finite generically étale cover of a trait -/

set_option autoImplicit false
noncomputable section

universe u v

open scoped TensorProduct

namespace Langlands.CommutativeAlgebra.NormalizedCover

variable (R F C : Type u) [CommRing R] [Field F] [Algebra R F] [CommRing C] [Algebra R C]

/-- Integral elements of the generic fibre, including all branches. -/
abbrev algebra := integralClosure R (F ⊗[R] C)

/-- The generic comparison from the integral closure to the original generic fibre. -/
def generic : F ⊗[R] algebra R F C →ₐ[F] F ⊗[R] C :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (integralClosure R (F ⊗[R] C)).val
    (fun _ _ => Commute.all _ _)

/-- Pullback from the original finite algebra to its normalization. -/
def pullback [Module.Finite R C] : C →ₐ[R] algebra R F C :=
  (Algebra.TensorProduct.includeRight : C →ₐ[R] F ⊗[R] C).codRestrict _ fun c =>
    (Algebra.IsIntegral.isIntegral c).map Algebra.TensorProduct.includeRight

@[simp] theorem coe_pullback [Module.Finite R C] (c : C) :
    (pullback R F C c : F ⊗[R] C) = 1 ⊗ₜ[R] c := rfl

theorem generic_pullback [Module.Finite R C] :
    (generic R F C).comp (Algebra.TensorProduct.lTensor (S := F) F (pullback R F C)) =
      AlgHom.id F (F ⊗[R] C) := by
  apply Algebra.TensorProduct.ext
  · ext
  · ext c
    simp [generic]

variable {R C} {W : Type v} [Group W] (ρ : W →* (C →ₐ[R] C))

/-- The group acts on the generic fibre over the fraction field. -/
def genericAction : W →* (F ⊗[R] C →ₐ[F] F ⊗[R] C) where
  toFun w := Algebra.TensorProduct.lTensor (S := F) F (ρ w)
  map_one' := by rw [map_one]; exact Algebra.TensorProduct.map_id
  map_mul' g h := by rw [map_mul]; exact Algebra.TensorProduct.map_id_comp (ρ g) (ρ h)

/-- Restrict the generic action to the integral elements. -/
def action : W →* (algebra R F C →ₐ[R] algebra R F C) where
  toFun w := ((genericAction F ρ w).restrictScalars R).mapIntegralClosure
  map_one' := by
    ext z : 1
    apply Subtype.ext
    rw [map_one]
    rfl
  map_mul' g h := by
    ext z : 1
    apply Subtype.ext
    rw [map_mul]
    rfl

@[simp] theorem coe_action (w : W) (z : algebra R F C) :
    (action F ρ w z : F ⊗[R] C) = genericAction F ρ w z := rfl

@[simp] theorem action_pullback [Module.Finite R C] (w : W) (c : C) :
    action F ρ w (pullback R F C c) = pullback R F C (ρ w c) := by
  apply Subtype.ext
  rfl

/-- The generic comparison is equivariant even before proving it is an isomorphism. -/
theorem generic_action (w : W) :
    (generic R F C).comp (genericAction F (action F ρ) w) =
      (genericAction F ρ w).comp (generic R F C) := by
  apply Algebra.TensorProduct.ext
  · ext
  · ext z
    change generic R F C (1 ⊗ₜ[R] action F ρ w z) =
      genericAction F ρ w (generic R F C (1 ⊗ₜ[R] z))
    simp [generic, ← Algebra.TensorProduct.one_def]

/-- The integral closure gives the finite free normalization and does not change
  the generic fibre. The algebra map from `C` to its total ring of fractions
  is `includeRight`. -/
def NormalizationStatement : Prop :=
  ∀ (R F C : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [CommRing C] [Algebra R C]
    [Module.Finite R C] [Module.Free R C] [Algebra.Etale F (F ⊗[R] C)],
    letI : Algebra C (F ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
    IsFractionRing C (F ⊗[R] C) ∧ IsIntegralClosure (algebra R F C) C (F ⊗[R] C) ∧
    Function.Injective (pullback R F C) ∧ Function.Bijective (generic R F C) ∧
    Module.Finite R (algebra R F C) ∧ Module.Free R (algebra R F C) ∧
    Module.finrank R (algebra R F C) = Module.finrank R C

end Langlands.CommutativeAlgebra.NormalizedCover
