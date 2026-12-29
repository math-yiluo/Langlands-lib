import Langlands.Galois.Local.SeparableInertiaDefinitions
import Mathlib.RingTheory.Smooth.Basic

/-! # Detecting divisibility on sections over the integers of a separable closure -/

namespace Langlands.CommutativeAlgebra

open LocalGalois.Separable

universe u

/-- In a smooth algebra over the integers of a local field's separable closure,
divisibility by a nonzero scalar can be checked on all integral sections. -/
def SeparableSectionDivisibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type u} [CommRing A]
    [Algebra (sepClosureIntegers F) A] [Algebra.Smooth (sepClosureIntegers F) A]
    (d : sepClosureIntegers F), d ≠ 0 → ∀ a : A,
    (∀ x : A →ₐ[sepClosureIntegers F] sepClosureIntegers F, d ∣ x a) →
      algebraMap (sepClosureIntegers F) A d ∣ a

end Langlands.CommutativeAlgebra
