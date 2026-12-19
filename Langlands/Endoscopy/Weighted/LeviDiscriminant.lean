import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # The discriminant of a Levi element along a parabolic decomposition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe s l m

/-- First, `lieDiscriminant` is invariant under Lie algebra equivalences.
Second, let `e : 𝔩 → 𝔤` be an injective Lie algebra map into a finite dimensional
Lie algebra with `𝔤 = e 𝔩 ⊕ n ⊕ nBar`, and let `z ∈ 𝔩` be such that `ad (e z)`
stabilizes `n` and `nBar` and has kernel inside `e 𝔩`. Let `B` be a bilinear form
on `𝔤` for which `ad (e z)` is skew and which pairs `n` and `nBar` perfectly.
Then the discriminant of `e z` is the discriminant of `z` times
`(-1) ^ dim n * det (ad (e z) | n) ^ 2`. Over a nonarchimedean local field the
square-root discriminant factor of `e z` is the factor of `z` times the
normalized absolute value of `det (ad (e z) | n)`. -/
def LeviDiscriminantStatement : Prop :=
  (∀ {F : Type s} [Field F] {L₁ : Type l} [LieRing L₁] [LieAlgebra F L₁]
      {L₂ : Type m} [LieRing L₂] [LieAlgebra F L₂] (φ : L₁ ≃ₗ⁅F⁆ L₂) (y : L₁),
      lieDiscriminant F (φ y) = lieDiscriminant F y) ∧
  ∀ {F : Type s} [Field F] {𝔤 : Type l} [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤]
    {𝔩 : Type m} [LieRing 𝔩] [LieAlgebra F 𝔩] (e : 𝔩 →ₗ⁅F⁆ 𝔤) (n nBar : Submodule F 𝔤),
    Function.Injective e →
    IsCompl (LinearMap.range (e : 𝔩 →ₗ[F] 𝔤)) (n ⊔ nBar) → Disjoint n nBar →
    ∀ (z : 𝔩) (B : LinearMap.BilinForm F 𝔤),
    (∀ y : 𝔤, ⁅e z, y⁆ = 0 → y ∈ LinearMap.range (e : 𝔩 →ₗ[F] 𝔤)) →
    (∀ a b : 𝔤, B ⁅e z, a⁆ b = -B a ⁅e z, b⁆) →
    (∀ a ∈ n, (∀ b ∈ nBar, B a b = 0) → a = 0) →
    (∀ b ∈ nBar, (∀ a ∈ n, B a b = 0) → b = 0) →
    ∀ (hn : ∀ N ∈ n, LieAlgebra.ad F 𝔤 (e z) N ∈ n),
    (∀ N ∈ nBar, LieAlgebra.ad F 𝔤 (e z) N ∈ nBar) →
    lieDiscriminant F (e z) =
        lieDiscriminant F z * (-1) ^ Module.finrank F n *
          LinearMap.det ((LieAlgebra.ad F 𝔤 (e z)).restrict hn) ^ 2 ∧
      ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
        lieDiscriminantFactor F (e z) =
          lieDiscriminantFactor F z *
            LocalField.residueNormalizedAbsoluteValue F
              (LinearMap.det ((LieAlgebra.ad F 𝔤 (e z)).restrict hn))

end Langlands.Endoscopy.Weighted
