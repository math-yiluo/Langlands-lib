import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The Hopf trace formula for cochains -/

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.LinearAlgebra

universe u v

/-- The alternating trace on cochains equals the alternating trace on cohomology.
Each differential is presented as a surjection onto the next coboundary space
with the cocycles as kernel. -/
def HopfTraceStatement : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] {C : ℕ → Type v}
    [∀ q, AddCommGroup (C q)] [∀ q, Module 𝕜 (C q)] [∀ q, FiniteDimensional 𝕜 (C q)]
    (Z : ∀ q, Submodule 𝕜 (C q)) (B : ∀ q, Submodule 𝕜 (Z q))
    (A : ∀ q, Module.End 𝕜 (C q))
    (hZ : ∀ q, Set.MapsTo (A q) (Z q) (Z q))
    (hB : ∀ q, Set.MapsTo ((A q).restrict (hZ q)) (B q) (B q))
    (d : ∀ q, C q →ₗ[𝕜] B (q + 1)),
    (∀ q, Function.Surjective (d q)) →
    (∀ q, LinearMap.ker (d q) = Z q) →
    (∀ q, (d q).comp (A q) = (((A (q + 1)).restrict (hZ (q + 1))).restrict (hB (q + 1))).comp
      (d q)) →
    ∀ N : ℕ, Subsingleton (B 0) → Subsingleton (B (N + 1)) →
      (∑ q ∈ Finset.range (N + 1), (-1 : 𝕜) ^ q * LinearMap.trace 𝕜 (C q) (A q)) =
        ∑ q ∈ Finset.range (N + 1), (-1 : 𝕜) ^ q *
          LinearMap.trace 𝕜 (Z q ⧸ B q)
            ((B q).mapQ (B q) ((A q).restrict (hZ q)) (fun _ hx => hB q hx))

end Langlands.LinearAlgebra
