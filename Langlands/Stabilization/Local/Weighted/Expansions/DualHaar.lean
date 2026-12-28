import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The dual Haar normalization for Fourier restriction -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory

universe u

/-- Unitary characters trivial on an open subgroup. -/
def dualLevel {D : Type u} [CommGroup D] [TopologicalSpace D] (K : OpenSubgroup D) :
    Subgroup (PontryaginDual D) :=
  (PontryaginDual.map (⟨K.toSubgroup.subtype, continuous_subtype_val⟩ : K →ₜ* D)).toMonoidHom.ker

/-- Normalize the measure on the dual at every compact open level. -/
def IsDualHaar {D : Type u} [CommGroup D] [TopologicalSpace D] [MeasurableSpace D]
    [MeasurableSpace (PontryaginDual D)] (μ : Measure D) (ν : Measure (PontryaginDual D)) : Prop :=
  ∀ K : OpenSubgroup D, IsCompact (K : Set D) →
    μ.real (K : Set D) * ν.real (dualLevel K : Set (PontryaginDual D)) = 1

/-- Existence and orthogonality for the dual Haar measure of III.2.4(1). -/
def DualHaarStatement : Prop :=
  ∀ {D : Type u} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    (μ : Measure D) [μ.IsHaarMeasure],
    (∃ ν : Measure (PontryaginDual D), ν.IsHaarMeasure ∧ IsDualHaar μ ν) ∧
    ∀ K : OpenSubgroup D, IsCompact (K : Set D) →
      IsCompact (dualLevel K : Set (PontryaginDual D)) ∧
      IsOpen (dualLevel K : Set (PontryaginDual D)) ∧
      ∀ (ν : Measure (PontryaginDual D)) [ν.IsHaarMeasure], IsDualHaar μ ν → ∀ x : D,
        (∫ κ in (dualLevel K : Set (PontryaginDual D)), (κ x : ℂ) ∂ν) =
          (K : Set D).indicator (fun _ => (μ.real (K : Set D) : ℂ)⁻¹) x

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.DualHaarStatement
