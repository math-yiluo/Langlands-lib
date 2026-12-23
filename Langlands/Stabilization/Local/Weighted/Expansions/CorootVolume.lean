import Langlands.Stabilization.Local.Weighted.Expansions.BasisSum
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Normalized coroots and the descent factor in the logarithmic expansion -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Euclidean coroot normalized by the pairing one of II.3.10. -/
def IsNormalizedCoroot {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : Module.Dual ℝ E) (c : E) : Prop :=
  χ c = 1 ∧ ∀ x, ⟪c, x⟫ = ‖c‖ ^ 2 * χ x

/-- The signed factorization (3) on p. 297 and the two volume calculations
on p. 298. The vector `c` is the normalized coroot of the restricted
character, `b` that of the original character. -/
def CorootVolumeStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ (I : Type) (χ : (I → ℤ) → Module.Dual ℝ E) (c ρ : (I → ℤ) → E)
      (B : Finset (I → ℤ)),
      (∀ α ∈ B, χ α (c α) = 1) → (∀ α ∈ B, ∃ t : ℝ, ρ α = t • c α) →
      basisWeight χ ρ B = rootVolume c B * ∏ α ∈ B, χ α (ρ α)) ∧
    (∀ (U : Submodule ℝ E) (χ ψ : Module.Dual ℝ E) (c b : E),
      IsNormalizedCoroot χ c → IsNormalizedCoroot ψ b → c ∈ U →
      (∀ x ∈ U, ψ x = χ x) → 0 < χ b ∧ U.starProjection b = χ b • c) ∧
    (∀ (I K : Type) (res : (K → ℤ) → I → ℤ) (B : Finset (K → ℤ))
      (χ : (I → ℤ) → Module.Dual ℝ E) (ψ : (K → ℤ) → Module.Dual ℝ E)
      (c : (I → ℤ) → E) (b : (K → ℤ) → E) (aG aR aM aL : Submodule ℝ E),
      aG ≤ aM → aM ≤ aR → aG ≤ aL → descentD aG aR aM aL ≠ 0 →
      Set.InjOn res B →
      (∃ v : Module.Basis B ℝ (aR ⊓ aLᗮ : Submodule ℝ E), ∀ β, (v β : E) = b β) →
      (∀ β ∈ B, IsNormalizedCoroot (χ (res β)) (c (res β))) →
      (∀ β ∈ B, IsNormalizedCoroot (ψ β) (b β)) →
      (∀ β ∈ B, c (res β) ∈ aM ⊓ aGᗮ) →
      (∀ β ∈ B, ∀ x ∈ aM ⊓ aGᗮ, ψ β x = χ (res β) x) →
      rootVolume c (B.image res) * (∏ β ∈ B, χ (res β) (b β)) =
        descentD aG aR aM aL * rootVolume b B)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.IsNormalizedCoroot
#check Langlands.Stabilization.Local.Weighted.Expansions.CorootVolumeStatement
