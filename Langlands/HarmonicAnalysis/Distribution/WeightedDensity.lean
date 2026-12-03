import Langlands.HarmonicAnalysis.Distribution.LocalValuesDensity
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Local comparison and bounded representatives of densities -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Function MeasureTheory Set TopologicalSpace
open scoped _root_.Topology

section Uniqueness

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Local equality on Schwartz–Bruhat tests identifies locally integrable densities
almost everywhere on the open test region. -/
theorem ae_eq_of_density_eq_on_open {μ : Measure X} {U : Set X} (hU : IsOpen U)
    {θ ρ : X → ℂ} (hθ : LocallyIntegrable θ μ) (hρ : LocallyIntegrable ρ μ)
    (h : ∀ f : SchwartzBruhat X, Function.support (f : X → ℂ) ⊆ U →
      (∫ x, θ x * f x ∂μ) = ∫ x, ρ x * f x ∂μ) :
    θ =ᵐ[μ.restrict U] ρ := by
  have hClopen (K : Set X) (hKc : IsCompact K) (hK : IsClopen K) (hKU : K ⊆ U) :
      (∫ x in K, θ x ∂μ) = ∫ x in K, ρ x ∂μ := by
    let f := Hecke.TestFunction.characteristic hK hKc
    have hf : Function.support (f : X → ℂ) ⊆ U := by
      rw [Hecke.TestFunction.support_characteristic]
      exact hKU
    rw [← integral_indicator hK.isOpen.measurableSet,
      ← integral_indicator hK.isOpen.measurableSet]
    convert h f hf using 2 <;> funext x <;>
      by_cases hx : x ∈ K <;> simp [f, Hecke.TestFunction.characteristic_apply, hx]
  have hLocal (K : Set X) (hKc : IsCompact K) (hK : IsClopen K) (hKU : K ⊆ U) :
      θ =ᵐ[μ.restrict K] ρ := by
    apply ae_eq_of_setIntegral_compactClopen
      (hθ.integrableOn_isCompact hKc) (hρ.integrableOn_isCompact hKc) (hClopen K hKc hK hKU)
    intro C hCc hC
    rw [Measure.restrict_restrict hC.isOpen.measurableSet]
    exact hClopen (C ∩ K) (hCc.inter_right hK.isClosed) (hC.inter hK)
      (inter_subset_right.trans hKU)
  let B : Set (Set X) := {K | IsCompact K ∧ IsClopen K}
  have hB : IsTopologicalBasis B := isTopologicalBasis_of_isOpen_of_nhds (fun _ hK => hK.2.2)
    (fun _ _ hx hV => by
      obtain ⟨K, hKc, hK, hxK, hKV⟩ := exists_compact_clopen (hV.mem_nhds hx)
      exact ⟨K, ⟨hKc, hK⟩, hxK, hKV⟩)
  obtain ⟨S, hSB, hS, hcover⟩ := hB.exists_countable_biUnion_of_isOpen hU
  rw [hcover]
  exact (ae_eq_restrict_biUnion_iff id hS θ ρ).2 fun K hK =>
    hLocal K (hSB hK).1 (hSB hK).2 (by
      rw [hcover]
      exact fun _ hx => mem_iUnion₂.mpr ⟨K, hK, hx⟩)

end Uniqueness

section Representatives

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Essential weighted bounds on all compact sets give pointwise weighted bounds
for one almost-everywhere equal representative. -/
def WeightedDensityRepresentativeStatement [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [BorelSpace X] (μ : Measure X) (w : X → ℝ) (θ : X → ℂ) : Prop :=
  (∀ K : Set X, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂μ.restrict K, ‖θ x‖ * w x ≤ C) →
    ∃ Θ : X → ℂ, Θ =ᵐ[μ] θ ∧
      ∀ K : Set X, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ‖Θ x‖ * w x ≤ C

theorem exists_weightedDensityRepresentative [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [BorelSpace X] (μ : Measure X) (w : X → ℝ) (θ : X → ℂ) :
    WeightedDensityRepresentativeStatement μ w θ := by
  classical
  intro h
  let L := CompactExhaustion.choice X
  choose C hC using fun n => h (L n) (L.isCompact n)
  let good (x : X) := ∀ n, x ∈ L n → ‖θ x‖ * w x ≤ C n
  have hGood : ∀ᵐ x ∂μ, good x := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_restrict_iff' (L.isCompact n).isClosed.measurableSet).mp (hC n)
  let Θ (x : X) := if good x then θ x else 0
  refine ⟨Θ, hGood.mono (fun x hx => ite_eq_left hx), fun K hK => ?_⟩
  obtain ⟨n, hn⟩ := L.exists_superset_of_isCompact hK
  refine ⟨max (C n) 0, fun x hx => ?_⟩
  by_cases hg : good x
  · rw [show Θ x = θ x from ite_eq_left hg]
    exact (hg n (hn hx)).trans (le_max_left _ _)
  · rw [show Θ x = 0 from ite_eq_right hg, norm_zero, zero_mul]
    exact le_max_right _ _

end Representatives

end Langlands.HarmonicAnalysis.Distribution
