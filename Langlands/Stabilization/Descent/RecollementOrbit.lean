import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Topology.Neighborhoods
import Mathlib.Algebra.BigOperators.Finprod

/-! # Vanishing of the regular sum by recollement on translation orbits -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Topology

/-- The test space and distribution at one base point of a translation orbit.
The operators `change` act on tests by pointwise multiplication. The support
condition is expressed by annihilation of tests vanishing on a stable neighborhood. -/
structure RecollementOrbit (Z : Type*) where
  X : Type*
  [topology : TopologicalSpace X]
  ε : X
  stable : X → X → Prop
  T : Type*
  [add : AddCommGroup T]
  [module : Module ℂ T]
  eval : T →ₗ[ℂ] (X → ℂ)
  distribution : Module.Dual ℂ T
  support : ∀ (φ : T) (U : Set X), U ∈ 𝓝 ε → (∀ x ∈ U, ∀ y, stable x y → y ∈ U) →
    (∀ x ∈ U, eval φ x = 0) → distribution φ = 0
  multiplier : Z → X → ℂ
  change : Z → T →ₗ[ℂ] T
  action : ∀ z φ x, eval (change z φ) x = multiplier z x * eval φ x

attribute [instance] RecollementOrbit.topology RecollementOrbit.add RecollementOrbit.module

namespace RecollementOrbit

variable {Z : Type*} (o : RecollementOrbit Z)

/-- Transport of the distribution, dual to the change of tests. -/
def transport (z : Z) : Module.Dual ℂ o.T := o.distribution.comp (o.change z)

/-- Cancellation of the multipliers as in MW VI.6.10 (16). -/
def Cancels [Fintype Z] : Prop :=
  ∃ U ∈ 𝓝 o.ε, (∀ x ∈ U, ∀ y, o.stable x y → y ∈ U) ∧
    ∀ x ∈ U, ∑ z, o.multiplier z x = 0

end RecollementOrbit

universe u v w b

/-- From the stable-neighborhood identity to vanishing of the distribution
sum and of the regular auxiliary sum in MW VI.6.10 (14). -/
def RecollementOrbitStatement : Prop :=
  (∀ {Z : Type b} [Fintype Z] (o : RecollementOrbit.{b,u,v} Z),
    o.Cancels → ∑ z, o.transport z = 0) ∧
  ∀ {B : Type b} [CommGroup B] (Z : Subgroup B) [Fintype Z]
    {V : Type w} [Fintype V] (weight : B → ℂ) (orbital : B → V → ℂ),
    let term := fun s => weight s * ∏ v, orbital s v
    Function.HasFiniteSupport term →
    (∀ s, term s ≠ 0 → (∀ z : Z, weight (z.val * s) = weight s) ∧
      ∃ (o : RecollementOrbit.{b,u,v} Z) (S : Submodule ℂ (Module.Dual ℂ o.T))
        (A : S →ₗ[ℂ] ℂ) (h : ∀ z, o.transport z ∈ S),
        o.Cancels ∧ ∀ z : Z, ∏ v, orbital (z.val * s) v = A ⟨o.transport z, h z⟩) →
    (∀ s, ∑ z : Z, term (z.val * s) = 0) ∧ (∑ᶠ s, term s) = 0

end Langlands.Stabilization.Descent
