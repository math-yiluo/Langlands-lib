import Langlands.Representation.RealReductive.CuspidalCartanMoment

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

open MeasureTheory RealReductiveGroup
open scoped ContDiff

/-- The cusp space without compact Cartans and the identity limit in exponential coordinates
on a compact Cartan. The periodic function uses the conjugate of the unshifted denominator. -/
def CuspidalIdentityLimitStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ((¬ ∃ 𝔱 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔱) →
    ∀ f : G → ℂ, R.IsFullGroupCuspForm f → f = 0) ∧
  (ConnectedSpace G →
    ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∃ (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (L : List (𝔱 →ₗ[ℝ] ℂ)) (c : ℂ),
      R.IsPositiveSystem 𝔱 Δ ∧ L.Nodup ∧ (∀ α, α ∈ L ↔ α ∈ Δ) ∧ c ≠ 0 ∧
      ∀ f : G → ℂ, R.IsFullGroupCuspForm f →
      ∃ (φ : R.compactCartanSubgroup 𝔱 → ℂ) (F : 𝔱 → ℂ),
        Continuous φ ∧ ContDiff ℝ ∞ F ∧
        (∀ (X : 𝔱) (t : R.compactCartanSubgroup 𝔱), (t : G) = R.exp X →
          F X = Complex.exp (-(rho Δ X)) * φ t) ∧
        (∀ (X : 𝔱) (t : R.compactCartanSubgroup 𝔱), (t : G) = R.exp X → R.IsRegular (t : G) →
          φ t = (∏ᶠ α ∈ Δ, (1 - Complex.exp (α X))) *
            ∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) ∧
        L.foldr (fun α (g : 𝔱 → ℂ) X =>
          deriv (fun s : ℝ => g (X + s • R.corootVector 𝔱 α)) 0) F 0 = c * f 1)

end Langlands.RealReductive
