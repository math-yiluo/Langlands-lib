import Langlands.Representation.RealReductive.CuspidalSplitOrbital

/-! # Smooth extension on a compact Cartan in exponential coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- The regular exponential-coordinate formula for the compact Cartan integral,
with the usual Weyl denominator and full conjugation measure. -/
def RealReductiveGroup.AgreesWithCompactCartanIntegral
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) [MeasurableSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    (f : G → ℂ) (E : 𝔱 → ℂ) : Prop :=
  ∀ X : 𝔱, R.IsRegular (R.exp X) →
    E X = Complex.exp (rho Δ X) * (∏ᶠ α ∈ Δ, (1 - Complex.exp (-(α X)))) *
      ∫ x : R.zeroGroup, f ((x : G)⁻¹ * R.exp X * (x : G)) ∂μ

/-- Compact Cartan extension for Schwartz functions with vanishing split orbital integrals
on a connected group of inner type. -/
def CompactCartanOrbitalSmoothExtensionStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ Δ : Set (𝔱 →ₗ[ℝ] ℂ), R.IsPositiveSystem 𝔱 Δ →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (d : R.IwasawaCoordinates) (f : G → ℂ), R.schwartzSpace d (fun x => f (x : G)) →
    R.HasVanishingSplitOrbitalIntegrals (fun x => f (x : G)) →
    ∃ E : 𝔱 → ℂ, ContDiff ℝ ∞ E ∧ R.AgreesWithCompactCartanIntegral 𝔱 Δ μ f E


end Langlands.RealReductive
