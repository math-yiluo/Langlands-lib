import Langlands.Ngo.Local.PointedOrbitDescent
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Descent of torus points on a pointed cover -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative

universe u v w z t r s

section

variable {F : Type u} [CommRing F] {C : Type v} [CommRing C] [Algebra F C]
    {W : Type z} [Group W] {X : Type s} [AddCommGroup X]
    (ρ : W →* (C →ₐ[F] C)) (τ : W →* (X ≃ₗ[ℤ] X))

/-- Torus points on a cover that commute with the actions on functions and characters. -/
def orbitTorus : Subgroup (Multiplicative X →* Cˣ) where
  carrier := {p | ∀ w m, p (ofAdd (τ w m)) = Units.map (ρ w).toMonoidHom (p (ofAdd m))}
  one_mem' := by intro w m; simp
  mul_mem' := by
    intro a b ha hb w m
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, ha w m, hb w m, map_mul]
  inv_mem' := by
    intro a ha w m
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ha w m, map_inv]

/-- Evaluation on the chosen branch. -/
def orbitPointEval {L : Type w} [CommRing L] [Algebra F L] (x : C →ₐ[F] L) :
    orbitTorus ρ τ →* (Multiplicative X →* Lˣ) :=
  (MonoidHom.compHom (Units.map x.toMonoidHom)).comp (orbitTorus ρ τ).subtype

variable (R : Type r) [CommRing R] [Algebra R F] [Algebra R C] [IsScalarTower R F C]

/-- Restriction of the action on the generic algebra to integral elements. -/
def integralOrbitAction : W →* (integralClosure R C →ₐ[R] integralClosure R C) where
  toFun w := ((ρ w).restrictScalars R).mapIntegralClosure
  map_one' := by
    ext a : 1
    apply Subtype.ext
    rw [map_one]
    rfl
  map_mul' g h := by
    ext a : 1
    apply Subtype.ext
    rw [map_mul]
    rfl

/-- Geometric generic point of a section over the integral closure, evaluated on one branch. -/
def integralOrbitPointEval {L : Type w} [CommRing L] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] (x : C →ₐ[F] L) :
    orbitTorus (integralOrbitAction ρ R) τ →* (Multiplicative X →* Lˣ) :=
  orbitPointEval _ τ ((x.restrictScalars R).comp (integralClosure R C).val)

end

/-- Equivariant torus points are detected on one branch. The generic image is given by
inertia equivariance and the normalized integral image adds integrality of the values of
all characters, including negatives. -/
def OrbitTorusDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] {C : Type v} [CommRing C] [Algebra F C] [FiniteDimensional F C]
    {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {W : Type z} [Group W] [Finite W] {I : Type t} [Group I]
    {X : Type s} [AddCommGroup X] (ρ : W →* (C →ₐ[F] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (x : C →ₐ[F] L) (θ : I →* (L ≃ₐ[F] L)) (π : I →* W),
    Module.finrank F C = Nat.card W → Function.Injective (fun w => x.comp (ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (x a) = x (ρ (π i) a)) →
    let descends := fun p : Multiplicative X →* Lˣ =>
      ∀ i m, p (ofAdd (τ (π i) m)) = Units.map (θ i).toMonoidHom (p (ofAdd m))
    Function.Injective (orbitPointEval ρ τ x) ∧
    (∀ p, p ∈ (orbitPointEval ρ τ x).range ↔ descends p) ∧
    ∀ (R : Type r) [CommRing R] [Algebra R F] [Algebra R C] [Algebra R L]
      [IsScalarTower R F C] [IsScalarTower R F L],
      Function.Injective (integralOrbitPointEval ρ τ R x) ∧
      ∀ p, p ∈ (integralOrbitPointEval ρ τ R x).range ↔
        descends p ∧ ∀ m, IsIntegral R (p m : L)

end Langlands.Ngo.Local
