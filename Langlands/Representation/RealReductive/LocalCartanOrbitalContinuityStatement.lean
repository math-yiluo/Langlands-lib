import Langlands.Representation.RealReductive.WeylIntegrationStatement
import Langlands.Representation.RealReductive.HarishChandraParameter
import Langlands.Representation.RealReductive.Schwartz

/-! # Local continuity of discriminant-weighted orbital integrals -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup Filter
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The exponential viewed in the zero group when that subgroup is full. -/
def RealReductiveGroup.fullExp (h₀ : R.zeroGroup = ⊤) (X : R.lieAlgebra) : R.zeroGroup :=
  ⟨R.exp X, by rw [h₀]; trivial⟩

/-- The Cartan integrand of the Weyl formula in exponential coordinates. -/
def RealReductiveGroup.weylOrbitalExp (h₀ : R.zeroGroup = ⊤) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ) (X : 𝔥) : ℂ :=
  (|R.weylDiscriminant (R.exp X)| : ℝ) * cartanOrbitalIntegral 𝔥 ν (R.fullExp h₀ X) f

/-- Local sequential Schwartz continuity, in all uniform derivative seminorms
on the regular part of a small ball. Compare Wallach I, Theorem 7.4.10. -/
def LocalCartanOrbitalContinuityStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → ∀ h₀ : R.zeroGroup = ⊤, ConnectedSpace G →
  ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsThetaStableCartan 𝔥 →
  ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
    IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
  ∀ g : ℕ → R.zeroGroup → ℂ, (∀ k, R.schwartzSpace d (g k)) →
    (∀ l r s, Tendsto (fun k => schwartzDerivativeSeminorm d l r s (f - g k)) atTop (𝓝 0)) →
  let D := fun k => R.weylOrbitalExp h₀ 𝔥 ν (g k) - R.weylOrbitalExp h₀ 𝔥 ν f
  (∀ k, ContDiffOn ℝ ∞ (D k) {X : 𝔥 | ‖X‖ < δ ∧ R.IsRegularElement 𝔥 X}) ∧
    ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ j ≤ N, ∀ X : 𝔥, ‖X‖ < δ → R.IsRegularElement 𝔥 X →
        ‖iteratedFDeriv ℝ j (D k) X‖ ≤ ε

end Langlands.RealReductive
