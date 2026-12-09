import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Rank-one averages of compact unitary representations

The integral of a conjugated rank-one operator on an irreducible
finite-dimensional unitary space is the normalized trace times the identity.
The two vectors in the rank-one operator may be different.
-/

namespace Langlands.Archimedean

open InnerProductSpace MeasureTheory

noncomputable section

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : K →* (V →L[ℂ] V)) (η : Measure K)

/-- The operator-valued mean of a rank-one operator conjugated by the inverse
compact action. For a unitary action the conjugation moves both vectors. -/
def unitaryRankOneAverage (z w : V) : V →L[ℂ] V :=
  ∫ k : K, rankOne ℂ (σ k⁻¹ z) (σ k⁻¹ w) ∂η

/-- Schur averaging in the inverse-conjugation convention, with the scalar
expressed by the Hermitian pairing and the dimension. -/
theorem integral_inner_smul_inv_eq [IsProbabilityMeasure η] [η.IsMulRightInvariant]
    [FiniteDimensional ℂ V] (hσ : IsContinuousRepresentation σ)
    (hu : ∀ (k : K) (v : V), ‖σ k v‖ = ‖v‖) (hirr : IsTopologicallyIrreducible σ)
    (z w v : V) :
    (∫ k : K, inner ℂ w (σ k v) • σ k⁻¹ z ∂η) =
      (inner ℂ w z / (Module.finrank ℂ V : ℂ)) • v := by
  let : Nontrivial V := hirr.1
  let B (k : K) := rankOne ℂ (σ k⁻¹ z) (σ k⁻¹ w)
  let T := unitaryRankOneAverage σ η z w
  have horbit (u : V) : Continuous (fun k : K => σ k⁻¹ u) :=
    hσ.comp (continuous_inv.prodMk continuous_const)
  have hBcont : Continuous B :=
    ((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp
      ((innerSL ℂ).continuous.comp (horbit w))).clm_apply (horbit z)
  have hBint : Integrable B η :=
    hBcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have happly (u : V) : T u = ∫ k, B k u ∂η :=
    ((ContinuousLinearMap.apply ℂ V u).integral_comp_comm hBint).symm
  have hinner (k : K) (u u' : V) : inner ℂ (σ k u) (σ k u') = inner ℂ u u' :=
    (LinearMap.norm_map_iff_inner_map_map (σ k).toLinearMap).1 (hu k) u u'
  have hmul (k l : K) (u : V) : σ (k * l) u = σ k (σ l u) := by rw [map_mul]; rfl
  have htranslate (h k : K) (u : V) : B k (σ h u) = σ h (B (k * h) u) := by
    have hinv (u' : V) : σ h (σ (k * h)⁻¹ u') = σ k⁻¹ u' := by
      rw [← hmul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    simp only [B, rankOne_apply, map_smul, hinv]
    rw [← hinner h (σ (k * h)⁻¹ w) u, hinv]
  have hcomm (h : K) (u : V) : T (σ h u) = σ h (T u) := by
    simp only [happly]
    have hint : Integrable (fun k => B k u) η :=
      (ContinuousLinearMap.apply ℂ V u).integrable_comp hBint
    rw [← (σ h).integral_comp_comm hint]
    simp_rw [htranslate h]
    exact integral_mul_right_eq_self (fun k => σ h (B k u)) h
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.toLinearMap
  let W := Module.End.eigenspace T.toLinearMap c
  have hW (k : K) (u : V) (hu' : u ∈ W) : σ k u ∈ W := by
    rw [Module.End.mem_eigenspace_iff] at hu' ⊢
    change T u = c • u at hu'
    change T (σ k u) = c • σ k u
    rw [hcomm, hu', map_smul]
  have htop : W = ⊤ :=
    (hirr.2 W W.closed_of_finiteDimensional hW).resolve_left hc
  have hscalar : T.toLinearMap = c • (1 : Module.End ℂ V) := by
    ext u
    have hu' : u ∈ W := htop ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hu'
  let tr := ((LinearMap.trace ℂ V).comp
    (ContinuousLinearMap.coeLM ℂ : (V →L[ℂ] V) →ₗ[ℂ] Module.End ℂ V)).toContinuousLinearMap
  have htr (k : K) : tr (B k) = inner ℂ w z := by
    change (rankOne ℂ (σ k⁻¹ z) (σ k⁻¹ w)).trace ℂ V = _
    rw [trace_rankOne, hinner]
  have htrace : LinearMap.trace ℂ V T.toLinearMap = inner ℂ w z := calc
    _ = ∫ k, tr (B k) ∂η := (tr.integral_comp_comm hBint).symm
    _ = _ := by simp [htr]
  rw [hscalar, map_smul, LinearMap.trace_one, smul_eq_mul] at htrace
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hc' : c = inner ℂ w z / (Module.finrank ℂ V : ℂ) := (eq_div_iff hd).2 htrace
  calc
    _ = ∫ k, B k v ∂η := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      have hw : σ k (σ k⁻¹ w) = w := by
        rw [← hmul, mul_inv_cancel, map_one]
        rfl
      rw [show B k v = inner ℂ (σ k⁻¹ w) v • σ k⁻¹ z from rankOne_apply ..,
        ← hinner k (σ k⁻¹ w) v, hw]
    _ = T v := (happly v).symm
    _ = _ := by
      change T.toLinearMap v = _
      rw [hscalar, hc']
      rfl

end

end Langlands.Archimedean
