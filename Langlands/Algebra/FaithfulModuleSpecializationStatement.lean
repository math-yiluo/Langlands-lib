import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Nilpotent.Defs

/-! # Nilpotence after specialization of a faithful finite module -/

universe u v w w'

namespace Langlands

/-- Let a `C`-algebra act faithfully on a finite `C`-module `J`. If a power of
`a` sends `J` into `I • J`, then `a` acts nilpotently on any module `V` on
which the ideal `I` of `C` acts by zero. -/
@[pp_with_univ]
def FaithfulModuleSpecializationStatement
    (C : Type u) (A : Type v) (J : Type w) (V : Type w')
    [CommRing C] [Ring A] [Algebra C A]
    [AddCommGroup J] [Module C J] [Module.Finite C J]
    [AddCommGroup V] [Module C V] : Prop :=
  ∀ (j : A →ₐ[C] Module.End C J), Function.Injective j →
    ∀ (x : A →ₐ[C] Module.End C V) (I : Ideal C),
      (∀ c ∈ I, ∀ v : V, c • v = 0) →
      ∀ (a : A) (n : ℕ), LinearMap.range (j a ^ n) ≤ I • ⊤ → IsNilpotent (x a)

end Langlands
