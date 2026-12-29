import Langlands.LinearAlgebra.Witt.Maslov

/-!
# Intersection formula for the Maslov class

Fintzen–Kaletha, Appendix A.2, Lemma A.2.3.
-/

namespace Langlands.Witt

universe u

/-- The symmetric form on the middle subspace intersected with the sum of
its two neighbours, its radical, and its Witt class. -/
def MaslovIntersection : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : LinearMap.BilinForm k V), η.IsAlt → η.Nondegenerate →
    ∀ (L M N : Submodule k V),
      IsLagrangian η L → IsLagrangian η M → IsLagrangian η N →
      let W := M ⊓ (L ⊔ N)
      ∃ b : LinearMap.BilinForm k W,
        (∀ (x y : W) (x₁ y₁ : L) (x₃ y₃ : N),
          (x : V) = (x₁ : V) + x₃ → (y : V) = (y₁ : V) + y₃ →
          b x y = η x₁ y₃) ∧
        b.IsSymm ∧ (LinearMap.ker b).map W.subtype = (L ⊓ M) ⊔ (N ⊓ M) ∧
        classOf (LinearMap.BilinMap.toQuadraticMap b) = maslov η L M N

end Langlands.Witt
