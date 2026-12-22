import Langlands.LinearAlgebra.GMFamilies

/-! # Change of bottom Levi in the splitting formula -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Classical Langlands.GMFamily

universe u v

namespace LeviTriangle

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Type v} [SemilatticeSup Λ] (V : Λ → Submodule ℝ E)

/-- With bottom `R` fixed, `V i = 𝒜_R^i`. Extend `d_R^g(m,l)` by zero
outside the join condition. -/
def d (g m l : Λ) : ℝ :=
  if m ⊔ l = g then measureFactor (V m) (V l) (V g) else 0

/-- The coefficient `d_k^g(p,l)` uses the relative spaces over `k`. -/
def dAbove (k g p l : Λ) : ℝ :=
  if k ≤ p ∧ k ≤ l ∧ p ⊔ l = g then
    measureFactor ((V k)ᗮ ⊓ V p) ((V k)ᗮ ⊓ V l) ((V k)ᗮ ⊓ V g)
  else 0

end LeviTriangle

open LeviTriangle

/-- Mœglin–Waldspurger II.1.7(5), in the form used in X.4.2. The only
possible intermediate Levi is the join of `m` and `k`. -/
def LeviTriangleStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} [SemilatticeSup Λ] [Fintype Λ] (V : Λ → Submodule ℝ E),
    (∀ i j, V (i ⊔ j) = V i ⊔ V j) → ∀ g m k l,
      (∀ p, d V p m k * dAbove V k g p l =
        if k ≤ l ∧ p = m ⊔ k then d V g m l else 0) ∧
      (∑ p, d V p m k * dAbove V k g p l) = if k ≤ l then d V g m l else 0

end Langlands.Stabilization.Local.WeightedCharacters
