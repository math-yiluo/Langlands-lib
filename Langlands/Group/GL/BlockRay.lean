import Langlands.Group.GL.PrincipalLevelDominance

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape

universe u

/-- Strict contraction and separation of conjugators on compactly perturbed
central translates of the block Levi. The depth is uniform over all levels. -/
def BlockRayStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (π : Fˣ),
    Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) π →
    ∀ (a : ℕ → Fin B.length → Fˣ),
      (∀ i j, i < j → Tendsto (fun k => ((a k i * (a k j)⁻¹ : Fˣ) : F)) atTop (𝓝 0)) →
      ∀ S : Set (GeneralLinear n F), IsCompact S → S ⊆ B.leviSubgroup F →
      ∀ᶠ k : ℕ in atTop,
        let C := (fun x => B.blockScalar F (a k) * x) '' S
        (∀ x ∈ C, ∀ y ∈ C, ∀ g : GeneralLinear n F, x * g = g * y → g ∈ B.leviSubgroup F) ∧
        ∀ x ∈ C,
          (∀ d : ℕ, ∀ u ∈ rankPrincipalLevel F n d ⊓ B.unipotentSubgroup F,
            x * u * x⁻¹ ∈ rankPrincipalLevel F n (d + 1)) ∧
          (∀ d : ℕ, ∀ l ∈ rankPrincipalLevel F n d ⊓ B.oppositeUnipotentSubgroup F,
            x⁻¹ * l * x ∈ rankPrincipalLevel F n (d + 1)) ∧
          ∀ u ∈ B.unipotentSubgroup F,
            Tendsto (fun r : ℕ => x ^ r * u * (x ^ r)⁻¹) atTop (𝓝 1)

end Langlands.GeneralLinear.BlockShape
