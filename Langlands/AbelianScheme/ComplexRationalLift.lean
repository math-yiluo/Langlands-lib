import Langlands.AbelianScheme.ComplexRationalFullFaithfulness

/-! # Lifting rational endomorphism actions from complex Lie spaces -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Langlands.AbelianScheme.ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {X Y Z : AbelianScheme ComplexBase}

@[simp] theorem rationalCoordinateDifferential_id :
    u.rationalCoordinateDifferential (id0 X) = LinearMap.id := by
  simp [id0, Rationalization.identity, coordinateDifferential_id]

theorem rationalCoordinateDifferential_comp (f : Hom0 X Y) (g : Hom0 Y Z) :
    u.rationalCoordinateDifferential (comp0 X Y Z f g) =
      (u.rationalCoordinateDifferential g).comp (u.rationalCoordinateDifferential f) := by
  induction f using TensorProduct.inductionOn with
  | tmul q f =>
    induction g using TensorProduct.inductionOn with
    | tmul r g =>
      simp [coordinateDifferential_comp, LinearMap.smul_comp, LinearMap.comp_smul,
        smul_smul, mul_comm q r]
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂, LinearMap.add_comp]
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂, LinearMap.comp_add]

/-- The actual rational period image is the rational span of the integral
period lattice in the complex Lie coordinates. -/
theorem range_rationalPeriodInclusion (X : AbelianScheme ComplexBase) :
    LinearMap.range (u.rationalPeriodInclusion X) =
      Submodule.span ℚ ((u.obj X).periodLattice : Set (Fin (u.obj X).dimension → ℂ)) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      rw [rationalPeriodInclusion_tmul]
      exact Submodule.smul_mem _ q (Submodule.subset_span x.property)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    intro x hx
    exact ⟨(1 : ℚ) ⊗ₜ[ℤ] ⟨x, hx⟩, by simp⟩

variable {D : Type*} [Ring D] [Algebra ℚ D]
set_option quotPrecheck false in
local notation "V" => (Fin (u.obj X).dimension → ℂ)

/-- A rational algebra action on the actual Lie coordinates that preserves
rational periods lifts to the actual rational endomorphism algebra. -/
def liftRationalAction (hR : ComplexTorusFullFaithfulnessStatement)
    (ρ : D →+* Module.End ℂ V)
    (hρ : ∀ a x, x ∈ (u.obj X).periodLattice →
      ρ a x ∈ LinearMap.range (u.rationalPeriodInclusion X)) : D →ₐ[ℚ] End0 X := by
  let r (a : D) : Hom0 X X := (u.existsUnique_rationalHom_of_periods hR (ρ a) (hρ a)).choose
  have hr (a : D) : u.rationalCoordinateDifferential (r a) = ρ a :=
    (u.existsUnique_rationalHom_of_periods hR (ρ a) (hρ a)).choose_spec.1
  let hj := u.rationalCoordinateDifferential_injective (A := X) (B := X) hR
  let k : D →+* End0 X := by
    refine
      { toFun := fun a => CategoryTheory.End.of (X := Langlands.Rationalization.of X) (r a)
        map_one' := ?_
        map_mul' := ?_
        map_zero' := ?_
        map_add' := ?_ }
    · change CategoryTheory.End.of (X := Langlands.Rationalization.of X) (r 1) = CategoryTheory.End.of (X := Langlands.Rationalization.of X) (id0 X)
      congr 1
      exact hj (by rw [hr, map_one, rationalCoordinateDifferential_id] <;> rfl)
    · intro a b
      change CategoryTheory.End.of (X := Langlands.Rationalization.of X) (r (a * b)) = CategoryTheory.End.of (X := Langlands.Rationalization.of X) (comp0 X X X (r b) (r a))
      congr 1
      exact hj (by rw [hr, map_mul, rationalCoordinateDifferential_comp, hr, hr] <;> rfl)
    · change CategoryTheory.End.of (X := Langlands.Rationalization.of X) (r 0) = CategoryTheory.End.of (X := Langlands.Rationalization.of X) (0 : Hom0 X X)
      congr 1
      exact hj (by rw [hr, map_zero, map_zero])
    · intro a b
      change CategoryTheory.End.of (X := Langlands.Rationalization.of X) (r (a + b)) = CategoryTheory.End.of (X := Langlands.Rationalization.of X) (r a + r b)
      congr 1
      exact hj (by rw [hr, map_add, map_add, hr, hr])
  exact k.toRatAlgHom

@[simp] theorem rationalCoordinateDifferential_liftRationalAction
    (hR : ComplexTorusFullFaithfulnessStatement) (ρ : D →+* Module.End ℂ V)
    (hρ : ∀ a x, x ∈ (u.obj X).periodLattice →
      ρ a x ∈ LinearMap.range (u.rationalPeriodInclusion X)) (a : D) :
    u.rationalCoordinateDifferential ((u.liftRationalAction hR ρ hρ a).asHom) = ρ a :=
  (u.existsUnique_rationalHom_of_periods hR (ρ a) (hρ a)).choose_spec.1

end Langlands.AbelianScheme.ComplexExponentialSystem
