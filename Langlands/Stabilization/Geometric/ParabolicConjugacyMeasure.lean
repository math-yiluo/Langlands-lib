import Langlands.Stabilization.Geometric.ConjugacyMeasure
import Langlands.Representation.Aubert.General.SemidirectModularCharacter

/-! # Parabolic induction of conjugation invariant measures -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Aubert.General
open scoped ENNReal

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

section

variable {G : Type u} [Group G] {M U K : Subgroup G}

/-- Multiply the Levi and radical factors and conjugate by the compact factor. -/
def parabolicOrbitMap (z : (M × U) × K) : G :=
  (z.2 : G)⁻¹ * ((z.1.1 : G) * (z.1.2 : G)) * (z.2 : G)

/-- The positive measure obtained by radical integration and compact averaging. -/
def parabolicMeasure [MeasurableSpace G] (ν : Measure M) (du : Measure U)
    (dk : Measure K) : Measure G :=
  ((ν.prod du).prod dk).map parabolicOrbitMap

end

/-- Induction preserves local finiteness and conjugacy invariance. For an input
on one orbit, invariant null sets are detected on a single radical translate. -/
def ParabolicConjugacyMeasureStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {P M U K : Subgroup G} [LocallyCompactSpace M] [LocallyCompactSpace U]
    (h : IsSemidirectDecomposition P M U), Continuous h.projection → IsClosed (P : Set G) →
    IsCompact (K : Set G) → (∀ g : G, ∃ p : P, ∃ k ∈ K, (p : G) * k = g) →
    (∀ m : M, modularCharacter m = 1) → (∀ u : U, modularCharacter u = 1) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (du : Measure U) [du.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
      (ν : Measure M) [IsFiniteMeasureOnCompacts ν], ConjugacyInvariant ν →
      let ρ := parabolicMeasure ν du dk
      IsFiniteMeasureOnCompacts ρ ∧ ConjugacyInvariant ρ ∧
      (∀ f : G → ℝ≥0∞, Measurable f →
        (∫⁻ a, f a ∂ρ) = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ u : U,
          f ((k : G)⁻¹ * ((m : G) * (u : G)) * (k : G)) ∂du ∂ν ∂dk) ∧
      (∀ f : G → ℂ, Integrable f ρ →
        (∫ a, f a ∂ρ) = ∫ m : M, ∫ u : U, ∫ k : K,
          f ((k : G)⁻¹ * ((m : G) * (u : G)) * (k : G)) ∂dk ∂du ∂ν) ∧
      (ν ≠ 0 → ∀ x : M, (∀ᵐ m ∂ν, IsConj x m) →
        ∀ S : Set G, MeasurableSet S → (∀ a g : G, a ∈ S → g⁻¹ * a * g ∈ S) →
          ((∀ᵐ a ∂ρ, a ∈ S) ↔ ∀ᵐ u : U ∂du, (x : G) * (u : G) ∈ S))

end Langlands.Stabilization.Geometric
