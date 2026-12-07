import Langlands.Representation.Archimedean.CompactFiniteSmoothness
import Langlands.Representation.Archimedean.CompactSmoothAverage
import Langlands.Representation.Archimedean.LieGroupSmoothDensity

/-! # Smoothness of compact-finite vectors on a Lie group

In an admissible continuous Banach representation of a finite-dimensional Lie group, every
vector with a finite-dimensional orbit span under a compact subgroup is smooth. This is
`isSmoothVector_of_normCompactFinite` with the unit group of a Banach algebra replaced by an
arbitrary Lie group. See `LieGroupCompactFiniteSmoothness.md`.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [ChartedSpace 𝔤 G] [LieGroup 𝓘(ℝ, 𝔤) ∞ G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (R : G →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)

section WeightedOrbit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] (j : C(X, G)) (w : C(X, ℂ))

include μ in
/-- If a compactly parametrized weighted orbit average has finite-dimensional range, every
vector in its range is smooth: smooth vectors are dense, their averages are smooth, and the
smooth vectors of a finite-dimensional range form a closed subspace. -/
theorem isSmoothVector_compactWeightedOrbit_lieGroup_of_finiteRange
    (hfin : FiniteDimensional ℂ (compactWeightedOrbit ν R hR j w).toLinearMap.range) (v : E) :
    IsSmoothVector 𝓘(ℝ, 𝔤) R (compactWeightedOrbit ν R hR j w v) := by
  let T := compactWeightedOrbit ν R hR j w
  let M := T.toLinearMap.range
  let F : E →L[ℂ] M := T.codRestrict M (fun u => ⟨u, rfl⟩)
  let S := (smoothVectors 𝓘(ℝ, 𝔤) R).comap M.subtype
  let : FiniteDimensional ℂ M := hfin
  have hclosed : IsClosed (F ⁻¹' (S : Set M)) :=
    S.closed_of_finiteDimensional.preimage F.continuous
  have hle : (smoothVectors 𝓘(ℝ, 𝔤) R : Set E) ⊆ F ⁻¹' (S : Set M) := by
    intro u hu
    change IsSmoothVector 𝓘(ℝ, 𝔤) R (compactWeightedOrbit ν R hR j w u)
    rw [compactWeightedOrbit_apply]
    exact CompactSmoothAverage.isSmoothVector_orbitIntegral R ν w j hu
  have hdense := lieGroupSmoothDensity 𝔤 G μ E R
    (fun u => hR.comp (continuous_id.prodMk continuous_const))
  exact closure_minimal hle hclosed (hdense v)

end WeightedOrbit

variable (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

local notation "j" => (ContinuousMap.mk Subtype.val continuous_subtype_val : C(K, G))

include μ ν hR in
/-- **Compact-finite vectors are smooth.** In an admissible continuous Banach representation
of a finite-dimensional Lie group, every vector whose orbit under a compact subgroup spans a
finite-dimensional space is smooth. -/
theorem isSmoothVector_of_normCompactFinite_lieGroup (hadm : IsAdmissible R K)
    (v : E) (hK : FiniteVectors.IsFiniteVector (normCompactRepresentation K R) v) :
    IsSmoothVector 𝓘(ℝ, 𝔤) R v := by
  let ρ := normCompactRepresentation K R
  let M := FiniteVectors.orbitSubrepresentation ρ v
  let : FiniteDimensional ℂ M.toSubmodule := hK
  let d := Module.finrank ℂ M.toSubmodule
  let b := Module.finBasis ℂ M.toSubmodule
  let τ := Langlands.KFiniteDual.subMatrix M
  have hτ : Continuous τ := by
    refine continuous_matrix fun i l => ?_
    have h : Continuous (fun k : K => M.toRepresentation k (b l)) :=
      (hR.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
    exact ((b.coord i).toContinuousLinearMap.continuous.comp h).congr
      (fun k => (Langlands.KFiniteDual.subMatrix_apply M k i l).symm)
  let vM : M.toSubmodule := ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩
  let u := b.equivFun vM
  let W := fun i : Fin d => compactInverseCoordinateWeight τ hτ i
  let P := fun i : Fin d => compactWeightedOrbit ν R hR j (W i u)
  have hP (i : Fin d) : FiniteDimensional ℂ (P i).toLinearMap.range :=
    finiteDimensional_range_compactWeightedOrbit K ν R hR τ (W i)
      (compactInverseCoordinateWeight_translate τ hτ i) hadm hτ u
  have hs (i : Fin d) : P i (b i : E) ∈ smoothVectors 𝓘(ℝ, 𝔤) R :=
    isSmoothVector_compactWeightedOrbit_lieGroup_of_finiteRange μ R hR ν j (W i u) (hP i) (b i)
  have hsum : (∑ i, P i (b i : E)) = v := by
    simp only [P, compactWeightedOrbit_apply]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      integrable_compactWeightedOrbit ν R hR j (W i u) (b i : E))]
    calc
      _ = ∫ _ : K, v ∂ν := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change (∑ i : Fin d, W i u k • R (k : G) (b i : E)) = v
        have hrep : b.equivFun.symm (τ k⁻¹ *ᵥ u) = M.toRepresentation k⁻¹ vM := by
          have h := Langlands.KFiniteDual.equivFun_symm_coordRep M k⁻¹ u
          rw [Langlands.KFiniteDual.coordRep_apply] at h
          change b.equivFun.symm (τ k⁻¹ *ᵥ u) =
            M.toRepresentation k⁻¹ (b.equivFun.symm u) at h
          rw [h]
          exact congrArg (M.toRepresentation k⁻¹) (b.equivFun.symm_apply_apply vM)
        have hcoord : (∑ i : Fin d, W i u k • (b i : E)) = R ((k⁻¹ : K) : G) v := by
          calc
            _ = ((b.equivFun.symm (τ k⁻¹ *ᵥ u) : M.toSubmodule) : E) := by
              change (∑ i : Fin d, (τ k⁻¹ *ᵥ u) i • M.toSubmodule.subtype (b i)) =
                M.toSubmodule.subtype (b.equivFun.symm (τ k⁻¹ *ᵥ u))
              have h := congrArg M.toSubmodule.subtype
                (b.equivFun_symm_apply (τ k⁻¹ *ᵥ u)).symm
              simpa only [map_sum, map_smul] using h
            _ = _ := congrArg M.toSubmodule.subtype hrep
        simp_rw [← map_smul]
        rw [← map_sum, hcoord, ← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul,
          mul_inv_cancel, Subgroup.coe_one, map_one, one_apply_eq_self]
      _ = _ := by simp [integral_const, Measure.real]
  rw [← hsum]
  exact (smoothVectors 𝓘(ℝ, 𝔤) R).sum_mem (fun i _ => hs i)

end Langlands.Archimedean
