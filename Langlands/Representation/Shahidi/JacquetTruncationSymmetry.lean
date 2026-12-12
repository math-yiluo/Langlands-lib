import Langlands.HarmonicAnalysis.AlgebraicIntegrand
import Langlands.HarmonicAnalysis.SmoothWeakIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Evaluation on a compact open Jacquet truncation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open Function HarmonicAnalysis MeasureTheory Set

universe uX uV

variable {X : Type uX} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (μ : Measure X) {L : Set X} (hLc : IsCompact L) (hLo : IsOpen L)
  (f : X → V) (hf : IsLocallyConstant f)

private def jacquetTruncationSimpleFunc : SimpleFunc X V :=
  compactlySupportedSimpleFunc (L.indicator f)
    (LocallyConstant.indicator ⟨f, hf⟩ ⟨hLc.isClosed, hLo⟩).isLocallyConstant
    (HasCompactSupport.intro hLc fun _ hx => indicator_of_notMem hx f)

/-- The vector integral on a compact open truncation of a locally constant
Jacquet integrand. It is the finite algebraic integral in the carrier. -/
def jacquetTruncationVector : V :=
  AlgebraicIntegral.integral μ (jacquetTruncationSimpleFunc hLc hLo f hf)

variable [IsFiniteMeasureOnCompacts μ]

omit [Module ℂ V] in
private theorem jacquetTruncationSimpleFunc_finMeasSupp :
    (jacquetTruncationSimpleFunc hLc hLo f hf).FinMeasSupp μ :=
  compactlySupportedSimpleFunc_finMeasSupp μ _ _ _

/-- A linear functional evaluates the vector truncation by the scalar
Bochner integral with the same cutoff. -/
theorem linear_jacquetTruncationVector (ℓ : V →ₗ[ℂ] ℂ) :
    ℓ (jacquetTruncationVector μ hLc hLo f hf) = ∫ x in L, ℓ (f x) ∂μ := by
  have hs := jacquetTruncationSimpleFunc_finMeasSupp μ hLc hLo f hf
  rw [jacquetTruncationVector, ← AlgebraicIntegral.integral_linearMap _ hs ℓ,
    AlgebraicIntegral.integral_eq_bochner _ (hs.map ℓ.map_zero), ← integral_indicator hLo.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with x
  change ℓ (L.indicator f x) = L.indicator (fun y => ℓ (f y)) x
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

/-- A measure-preserving symmetry of both the cutoff and the integrand fixes
the vector truncation. -/
theorem jacquetTruncationVector_fixed (A : V →ₗ[ℂ] V)
    (e : X → X) (he : MeasurePreserving e μ μ) (hL : e ⁻¹' L = L)
    (hcov : ∀ x, A (f x) = f (e x)) :
    A (jacquetTruncationVector μ hLc hLo f hf) = jacquetTruncationVector μ hLc hLo f hf := by
  let g := jacquetTruncationSimpleFunc hLc hLo f hf
  have hs : g.FinMeasSupp μ := jacquetTruncationSimpleFunc_finMeasSupp μ hLc hLo f hf
  have hg : g.map A = g.comp e he.measurable := by
    ext x
    change A (L.indicator f x) = L.indicator f (e x)
    have hmem : e x ∈ L ↔ x ∈ L := by rw [← mem_preimage, hL]
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), hcov]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun hx' => hx (hmem.mp hx')), map_zero]
  change A (AlgebraicIntegral.integral μ g) = AlgebraicIntegral.integral μ g
  rw [← AlgebraicIntegral.integral_linearMap _ hs A, hg,
    AlgebraicIntegral.integral_comp_measurePreserving _ e he]

variable {H : Type*} [Group H] (ρ : Representation ℂ H V)

include hLc hLo hf in
/-- Two functionals agreeing on the vectors fixed by the truncation
symmetries have equal scalar truncations. The acting subgroup can be a
subgroup of a smaller Levi block. -/
theorem jacquetTruncation_eq_of_agreesOnFixedVectors
    (K : Subgroup H) (act : H → X → X)
    (hpres : ∀ k ∈ K, MeasurePreserving (act k) μ μ)
    (hL : ∀ k ∈ K, act k ⁻¹' L = L)
    (hcov : ∀ k ∈ K, ∀ x, ρ k (f x) = f (act k x))
    (ℓ ℓ' : V →ₗ[ℂ] ℂ) (hℓ : ∀ v ∈ fixedVectors ρ K, ℓ v = ℓ' v) :
    (∫ x in L, ℓ (f x) ∂μ) = ∫ x in L, ℓ' (f x) ∂μ := by
  rw [← linear_jacquetTruncationVector μ hLc hLo f hf ℓ,
    ← linear_jacquetTruncationVector μ hLc hLo f hf ℓ']
  apply hℓ
  intro k
  exact jacquetTruncationVector_fixed μ hLc hLo f hf (ρ k) (act k)
    (hpres k k.property) (hL k k.property) (hcov k k.property)

end Langlands.Shahidi
