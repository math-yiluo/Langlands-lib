import Langlands.Stabilization.Local.Weighted.Expansions.DualHaar
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Index

/-! # Finite decomposition by restriction of the dual variable -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory

universe u v

/-- Restriction of a unitary character as an algebraic character on a subgroup. -/
def compactCharacter {D : Type u} [CommGroup D] [TopologicalSpace D]
    (C : Subgroup D) (κ : PontryaginDual D) : C →* ℂˣ :=
  Circle.toUnits.comp (κ.toMonoidHom.comp C.subtype)

/-- Split an integral supported at a common level into a finite character sum
of probability integrals on translates of the annihilator of the compact group. -/
def DualCosetsStatement : Prop :=
  ∀ {D : Type u} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    {μ : Measure D} {ν : Measure (PontryaginDual D)} [μ.IsHaarMeasure] [ν.IsHaarMeasure],
    IsDualHaar μ ν → ∀ (C : Subgroup D) (ho : IsOpen (C : Set D)), IsCompact (C : Set D) →
    ∀ (N : Subgroup C), N.FiniteIndex →
    ∀ {U : Type v} [MeasurableSpace U] (du : Measure U) [IsProbabilityMeasure du]
      (w : U → PontryaginDual D), Measurable w →
    (let L := (dualLevel (⟨C, ho⟩ : OpenSubgroup D) : Set (PontryaginDual D))
     ν.restrict L = ν L • du.map w) →
    ∀ (F : PontryaginDual D → ℂ) (B : (C →* ℂˣ) → U → ℂ), Measurable F → Integrable F ν →
    (∀ κ, F κ ≠ 0 → N ≤ (compactCharacter C κ).ker) →
    (∀ χ, ¬ N ≤ χ.ker → B χ = 0) →
    (∀ χ, N ≤ χ.ker → ∃ κ, compactCharacter C κ = χ ∧ ∀ u, F (κ * w u) = B χ u) →
    (Function.support B).Finite ∧
    (∫ κ, F κ ∂ν) = (μ.real (C : Set D) : ℂ)⁻¹ * ∑ᶠ χ, ∫ u, B χ u ∂du

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.DualCosetsStatement
