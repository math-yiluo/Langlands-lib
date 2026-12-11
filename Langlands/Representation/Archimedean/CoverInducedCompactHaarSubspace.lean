import Langlands.Representation.Archimedean.CoverInducedCompactHaarAveraging
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Closed invariant subspaces in the compact Haar realization -/

noncomputable section

open Function MeasureTheory Set Topology
open scoped ContDiff Manifold
open Langlands.Analysis Langlands.RealReductive

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p

/-- The continuous weights in the compact picture that are smooth along all
compact one-parameter subgroups. -/
def smoothCoverCompactWeights : Set C(K, ℂ) :=
  {ψ | IsSmoothAlong (R.compactOneParameter p) ψ}

include hp in
/-- Smooth weights are uniformly dense, by smooth approximation in the
lifted compact charts. -/
theorem dense_smoothCoverCompactWeights :
    Dense (smoothCoverCompactWeights p (R := R)) := by
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨g, hg, _⟩ := f.continuous.exists_contMDiff_approx 𝓘(ℝ, R.compactLieAlgebra) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨⟨g, g.contMDiff.continuous⟩, (ContinuousMap.dist_lt_iff hε).2 hg, ?_⟩
  exact (R.contMDiff_coverCompact_iff_isSmoothAlong p hp).mp g.contMDiff

variable (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (τ : P.coverM p →* (W →L[ℂ] W)) (hτ : ∀ m v, ‖τ m v‖ = ‖v‖)
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

local notation "H" => Lp W 2 μ
local notation "V" => InducedFamilyCompactPicture p P τ
local notation "j" => inducedFamilyCompactToLp p P hp τ μ
local notation "σ" => inducedFamilyCompactContinuousAction p P hp τ
local notation "avg" => inducedFamilyCompactAverage p P hp τ μ
local notation "D" => inducedFamilyCompactHaarClosure p P hp τ μ ⊤

omit [SecondCountableTopology K] [μ.IsHaarMeasure] in
include hτ in
theorem continuous_inducedFamilyCompactAverage_weight (v : V) :
    Continuous (fun ψ : C(K, ℂ) => avg ψ v) := by
  let : UniformSpace V := coverInducedCompactUniformSpace p P hp τ
  let : IsUniformAddGroup V := isUniformAddGroup_coverInducedCompactPicture p P hp τ
  let : T2Space V := t2Space_coverInducedCompactPicture p P hp τ
  let : PolynormableSpace ℝ V := polynormableSpace_coverInducedCompactPicture p P hp τ
  let : ContinuousSMul ℂ V := continuousSMul_inducedFamilyCompactPicture p P hp τ
  let : CompleteSpace V := completeSpace_coverInducedCompactPicture p P hp τ hτ
  have hEval : Continuous (fun x : C(K, ℂ) × K => x.1 x.2) := continuous_eval
  have hOrbit : Continuous (fun x : C(K, ℂ) × K => σ x.2 v) :=
    (continuous_orbit («σ» := σ)
      (continuous_inducedFamilyCompactAction p P hp τ) v).comp continuous_snd
  exact continuous_weakIntegral_of_continuous_uncurry (μ := μ) (C := univ)
    (F := fun (ψ : C(K, ℂ)) k => ψ k • σ k v) isCompact_univ
    (fun _ _ hk => (hk (mem_univ _)).elim) (hEval.smul hOrbit)

omit [SecondCountableTopology K] in
include hτ in
private theorem mem_of_all_inducedFamilyCompactAverage_mem
    (S : Submodule ℂ V) (hS : IsClosed (S : Set V)) (v : V)
    (havg : ∀ ψ : C(K, ℂ), avg ψ v ∈ S) : v ∈ S := by
  let : UniformSpace V := coverInducedCompactUniformSpace p P hp τ
  let : IsUniformAddGroup V := isUniformAddGroup_coverInducedCompactPicture p P hp τ
  let : T2Space V := t2Space_coverInducedCompactPicture p P hp τ
  let : PolynormableSpace ℝ V := polynormableSpace_coverInducedCompactPicture p P hp τ
  let : ContinuousSMul ℂ V := continuousSMul_inducedFamilyCompactPicture p P hp τ
  let : CompleteSpace V := completeSpace_coverInducedCompactPicture p P hp τ hτ
  show v ∈ (S : Set V)
  rw [← hS.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have h0 : {y : V | v + y ∈ U} ∈ 𝓝 (0 : V) :=
    (continuous_const_add v).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨q, hq, hball⟩ := exists_continuous_seminorm_ball_subset h0
  obtain ⟨ψ, hψ⟩ := exists_seminorm_compactAverage_sub_lt (μ := μ) («σ» := σ)
    (continuous_inducedFamilyCompactAction p P hp τ) q hq v (by norm_num : (0 : ℝ) < 1)
  have he : compactAverage μ σ ψ v = avg ψ v := rfl
  exact ⟨avg ψ v, by simpa [he] using hball _ hψ, havg ψ⟩

variable (hP : IsMinimalParabolicPair P)

include hτ hP in
/-- Intersecting the Haar closure of a closed compact-invariant smooth
subspace with the smooth compact picture recovers that subspace. -/
theorem inducedFamilyCompactToLp_mem_haarClosure_iff (S : Submodule ℂ V)
    (hS : IsClosed (S : Set V)) (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (v : V) :
    j v ∈ inducedFamilyCompactHaarClosure p P hp τ μ S ↔ v ∈ S := by
  constructor
  swap
  · intro hv
    exact Submodule.le_topologicalClosure _ ⟨v, hv, rfl⟩
  intro hv
  have hD (u : V) : j u ∈ D :=
    Submodule.le_topologicalClosure _ ⟨u, Submodule.mem_top, rfl⟩
  let i : V → D := fun u => ⟨j u, hD u⟩
  let Z : Set H := S.map (j).toLinearMap
  let B : Set D := (Subtype.val : D → H) ⁻¹' Z
  have himage : (Subtype.val : D → H) '' B = Z := by
    apply image_preimage_eq_of_subset
    rintro z ⟨u, hu, rfl⟩
    exact ⟨i u, rfl⟩
  have hi : i v ∈ closure B := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change j v ∈ closure ((Subtype.val : D → H) '' B)
    rw [himage]
    exact hv
  have havg (ψ : C(K, ℂ)) (hψ : ψ ∈ smoothCoverCompactWeights p (R := R)) :
      avg ψ v ∈ S := by
    let L := inducedFamilyCompactHaarAverage p P hp τ hτ μ hP ψ hψ
    have he (u : V) : L.val (i u) = avg ψ u :=
      inducedFamilyCompactToLp_injective p P hp τ μ
        ((L.property (i u)).trans (inducedFamilyCompactToLp_average p P hp τ hτ μ ψ u).symm)
    have hmaps : MapsTo L.val B S := by
      rintro x ⟨u, hu, hxu⟩
      have hx : x = i u := Subtype.ext hxu.symm
      rw [hx, he]
      exact inducedFamilyCompactAverage_mem p P hp τ hτ μ S hS hSσ ψ hu
    rw [← he]
    exact closure_minimal hmaps (hS.preimage L.val.continuous) hi
  apply mem_of_all_inducedFamilyCompactAverage_mem p hp P τ hτ μ S hS v
  intro ψ
  exact closure_minimal (fun ψ hψ => havg ψ hψ)
    (hS.preimage (continuous_inducedFamilyCompactAverage_weight p hp P τ hτ μ v))
    (dense_smoothCoverCompactWeights p hp ψ)

end Langlands.Archimedean
