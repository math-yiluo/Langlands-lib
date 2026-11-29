import Langlands.Representation.Archimedean.OrthogonalGroupAveraging
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Group.Integral

/-! # Compact averages on a cyclic orbit span -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (ν : Measure K) [IsFiniteMeasure ν] (ρ : K →* (E →L[ℂ] E))
  (hρ : Continuous fun p : K × E => ρ p.1 p.2)

omit [IsTopologicalGroup K] [SecondCountableTopology K] [CompleteSpace E] in
include hρ in
private theorem integrable_weightedOrbit (φ : C(K, ℂ)) (v : E) :
    Integrable (fun k => φ k • ρ k v) ν := by
  have h : Continuous (fun k => φ k • ρ k v) :=
    φ.continuous.smul (hρ.comp (continuous_id.prodMk continuous_const))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def integrateWeight (v : E) : C(K, ℂ) →ₗ[ℂ] E where
  toFun φ := ∫ k, φ k • ρ k v ∂ν
  map_add' φ ψ := by
    simp only [ContinuousMap.add_apply, add_smul]
    exact integral_add (integrable_weightedOrbit ν ρ hρ φ v)
      (integrable_weightedOrbit ν ρ hρ ψ v)
  map_smul' c φ := by
    simp [integral_smul, ← smul_smul]

/-- On the span of a cyclic orbit the image of one compact average is contained in
the image of the translated-weight space under integration against the cyclic vector. -/
private theorem map_span_orbit_le_range_integrateWeight [ν.IsMulRightInvariant]
    (W : Submodule ℂ C(K, ℂ))
    (hW : ∀ (a : K) (φ : W), φ.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈ W)
    (φ : W) (v : E) :
    (Submodule.span ℂ (Set.range fun k => ρ k v)).map (compactAverage ν hρ φ.val).toLinearMap ≤
      (integrateWeight ν ρ hρ v ∘ₗ W.subtype).range := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  let t : C(K, K) := ⟨fun k => k * a⁻¹, continuous_id.mul continuous_const⟩
  change compactAverage ν hρ φ.val (ρ a v) ∈ (integrateWeight ν ρ hρ v ∘ₗ W.subtype).range
  use ⟨φ.val.comp t, hW a⁻¹ φ⟩
  change (∫ k, φ.val (k * a⁻¹) • ρ k v ∂ν) = ∫ k, φ.val k • ρ k (ρ a v) ∂ν
  rw [← integral_mul_right_eq_self (fun k => φ.val (k * a⁻¹) • ρ k v) a]
  simp [map_mul, mul_apply_eq_comp]

/-- A cyclic compact action gives a dimension bound for the average of a weight
in a finite-dimensional right-translation-invariant space. -/
theorem finiteDimensional_range_compactAverage_of_cyclic [ν.IsMulRightInvariant]
    (W : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ (a : K) (φ : W), φ.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈ W)
    (φ : W) (v : E) (hv : Submodule.span ℂ (Set.range fun k => ρ k v) = ⊤) :
    FiniteDimensional ℂ (compactAverage ν hρ φ.val).toLinearMap.range ∧
      Module.finrank ℂ (compactAverage ν hρ φ.val).toLinearMap.range ≤ Module.finrank ℂ W := by
  have hle := map_span_orbit_le_range_integrateWeight ν ρ hρ W hW φ v
  rw [hv, Submodule.map_top] at hle
  exact ⟨Submodule.finiteDimensional_of_le hle,
    (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)⟩

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a unitary compact action the adjoint of an average uses conjugate weight
and inverse group elements. -/
theorem adjoint_compactAverage [ν.IsInvInvariant] (σ : K →* (H →L[ℂ] H))
    (hσ : Continuous fun p : K × H => σ p.1 p.2)
    (hU : ∀ k x y, ⟪σ k x, σ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (φ ψ : C(K, ℂ)) (hψ : ∀ k, ψ k = star (φ k⁻¹)) :
    (compactAverage ν hσ φ).adjoint = compactAverage ν hσ ψ := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, compactAverage_apply, compactAverage_apply]
  change innerSL ℂ x (∫ k, φ k • σ k y ∂ν) = innerSLFlip ℂ y (∫ k, ψ k • σ k x ∂ν)
  rw [← (innerSL ℂ x).integral_comp_comm (integrable_weightedOrbit ν σ hσ φ y),
    ← (innerSLFlip ℂ y).integral_comp_commSL (by simp) (integrable_weightedOrbit ν σ hσ ψ x)]
  rw [← integral_inv_eq_self (fun k => innerSLFlip ℂ y (ψ k • σ k x)) ν]
  apply integral_congr_ae
  filter_upwards [] with k
  have hstar (z : ℂ) : (starRingEnd ℂ) (star z) = z := star_star z
  simp only [innerSL_apply_apply, innerSLFlip_apply_apply, hψ, inv_inv, inner_smul_right,
    inner_smul_left, hstar]
  congr 1
  rw [← hU k (σ k⁻¹ x) y, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

end Adjoint

end Langlands.Archimedean
