import Langlands.Representation.RealReductive.CasimirMultiplierInterpolationProof
import Langlands.Representation.RealReductive.LefschetzCasimirVanishingProof
import Langlands.Representation.RealReductive.LefschetzDensityKFiniteProof
import Langlands.Representation.RealReductive.LefschetzDensityTraceComparisonProof
import Langlands.Representation.RealReductive.LefschetzScalarTestStatement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Proof of the Lefschetz trace identity for scalar infinitesimal characters -/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

theorem lefschetzScalarTest : LefschetzScalarTestStatement.{u, v, w, w₂} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R N Y s hAdapted hΩ _ _ μ _ F _ ρF dF hF θF L f r hr hM hPoint
  classical
  let Ω : R.envelopingCenter := ⟨R.casimir Y s, hΩ⟩
  let P := spectrum ℂ (UniversalEnvelopingAlgebra.lift ℂ dF Ω.val)
  let C := Set.range fun χ : R.envelopingCenter →ₐ[ℂ] ℂ => χ Ω
  have : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  have hP : P.Finite := Module.End.finite_spectrum _
  have hPC : (P ∩ C).Finite := hP.subset Set.inter_subset_left
  let S := hPC.toFinset
  have hS (c : ℂ) : c ∈ S ↔ c ∈ P ∩ C := hPC.mem_toFinset
  obtain ⟨α, hRadius, hα⟩ := casimirMultiplierInterpolation S r hr (by
    intro c hc
    obtain ⟨χ, rfl⟩ := ((hS c).mp hc).2
    exact hPoint χ)
  have hNormalize (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (hχ : χ Ω ∈ P) :
      α.transform (χ Ω) = 1 :=
    hα _ ((hS _).mpr ⟨hχ, ⟨χ, rfl⟩⟩)
  refine ⟨α, hRadius, hNormalize, ?_⟩
  intro V hadm ρ dπ hV χ hχ I A e he hCompact
  let h := R.lefschetzDensity F θF L
  have hCont : Continuous (fun k : R.maximalCompact => h k) :=
    (lefschetzDensityKFinite R F θF L).1.1
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  have hf := R.mem_smoothTestFunctions.mp (f α).property.1
  have hTrace := lefschetzDensityTraceComparison R V hadm μ h (f α)
    hCont hf.1.continuous hf.2 I (α.transform (χ Ω)) e hCompact
    (hM V hadm ρ dπ hV χ hχ α)
  have hValue : α.transform (χ Ω) * e = e := by
    by_cases hχP : χ Ω ∈ P
    · rw [hNormalize χ hχP, one_mul]
    · have hZero := lefschetzCasimirVanishing R Y s hAdapted ρ dπ ρF dF
        hV.2.2.2.2.2 hF.2.2.2.2.2 (χ Ω) (hχ Ω) hχP L A e he
      rw [hZero, mul_zero]
  rwa [hValue] at hTrace

end Langlands.RealReductive
