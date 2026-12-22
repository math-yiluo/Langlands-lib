import Langlands.Stabilization.Local.StableTransport
import Mathlib.MeasureTheory.Group.Integral

/-! # Central integration on the image of a height-compatible map -/

noncomputable section
open Classical MeasureTheory
open scoped ENNReal

namespace Langlands.Stabilization.Local.CentralAverage
open StableSystem

universe u v w r t

variable {Z : Type u} [CommGroup Z] [TopologicalSpace Z] [MeasurableSpace Z]
    {Γ : Type v} [MulAction Z Γ] {X : Type w} [AddCommGroup X] [Module ℂ X]

/-- Restriction of the output to a central orbit, with the character factor. -/
def integrand (χ : Z →* ℂˣ) (T : X →ₗ[ℂ] (Γ → ℂ)) (x : X) (γ : Γ) (z : Z) : ℂ :=
  T x (z • γ) * (χ z : ℂ)

def average (μ : Measure Z) (χ : Z →* ℂˣ) (T : X →ₗ[ℂ] (Γ → ℂ)) (x : X) (γ : Γ) : ℂ :=
  ∫ z, integrand χ T x γ z ∂μ

/-- Height compatibility on the output coordinates, finite height support on
compact inputs, compact central fibres, and continuity along central orbits. -/
structure HeightControl {Λ : Type r} (H : Γ → Λ) (cut : Λ → Module.End ℂ X)
    (T : X →ₗ[ℂ] (Γ → ℂ)) (Z : Type u) [CommGroup Z] [TopologicalSpace Z] [MulAction Z Γ] : Prop where
  finite : ∀ x, {a | cut a x ≠ 0}.Finite
  slice : ∀ x γ, T x γ = T (cut (H γ) x) γ
  compact : ∀ (γ : Γ) a, IsCompact {z : Z | H (z • γ) = a}
  continuous : ∀ x γ, Continuous (fun z : Z => T x (z • γ))

/-- The central integral of VIII.2.2 is convergent and descends to the
character quotient, with the same map for simultaneous rescaling of the
input projection and the central Haar measure. -/
def CentralAverageStatement : Prop :=
  ∀ {Z : Type u} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
    [LocallyCompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Γ : Type v} [MulAction Z Γ] {X : Type w} [AddCommGroup X] [Module ℂ X]
    {Λ : Type r} (H : Γ → Λ) (cut : Λ → Module.End ℂ X) (T : X →ₗ[ℂ] (Γ → ℂ)),
    HeightControl H cut T Z → ∀ (μ : Measure Z) [μ.IsHaarMeasure] (χ : Z →* ℂˣ),
    Continuous (fun z => (χ z : ℂ)) →
    (∀ x γ, HasCompactSupport (fun z : Z => T x (z • γ)) ∧ Integrable (integrand χ T x γ) μ) ∧
    ∀ {Y : Type t} [AddCommGroup Y] [Module ℂ Y] (P : X →ₗ[ℂ] Y) (τ : Z → Module.End ℂ X),
    CentralRelations χ P τ → (∀ z x γ, T (τ z x) γ = T x (z⁻¹ • γ)) →
    ∃! F : Y →ₗ[ℂ] (Γ → ℂ), (∀ x, F (P x) = average μ χ T x) ∧
      (∀ y z γ, F y (z • γ) = (χ z : ℂ)⁻¹ * F y γ) ∧
      ∀ (c : ℝ≥0∞) x, F ((c.toReal : ℂ) • P x) = average (c • μ) χ T x

end Langlands.Stabilization.Local.CentralAverage
