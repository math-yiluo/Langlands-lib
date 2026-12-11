import Langlands.Analysis.CompactGroupAverage
import Langlands.Analysis.FrechetClosedGraphLift
import Langlands.Representation.Archimedean.CoverCompactL2SmoothAveraging
import Langlands.Representation.Archimedean.CoverMinimalCompactHaar

/-! # Smooth averages of compact Haar classes of induced sections -/

noncomputable section

open Function MeasureTheory Set Topology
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
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (τ : P.coverM p →* (W →L[ℂ] W)) (hτ : ∀ m v, ‖τ m v‖ = ‖v‖)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

local notation "K" => R.coverMaximalCompact p
local notation "H" => Lp W 2 μ
local notation "V" => InducedFamilyCompactPicture p P τ
local notation "j" => inducedFamilyCompactToLp p P hp τ μ
local notation "σ" => inducedFamilyCompactContinuousAction p P hp τ
local notation "A" => (compactLeftRegularAverage μ : C(K, ℂ) →L[ℂ] H →L[ℂ] H)

/-- The weak average of a smooth compact picture vector against a continuous
weight. -/
def inducedFamilyCompactAverage (ψ : C(K, ℂ)) (v : V) : V :=
  weakIntegral μ fun k => ψ k • σ k v

omit [T2Space K] [SecondCountableTopology K] [μ.IsHaarMeasure] in
include hτ in
theorem hasWeakIntegral_inducedFamilyCompactAverage (ψ : C(K, ℂ)) (v : V) :
    HasWeakIntegral μ (fun k => ψ k • σ k v) (inducedFamilyCompactAverage p P hp τ μ ψ v) := by
  let : UniformSpace V := coverInducedCompactUniformSpace p P hp τ
  let : IsUniformAddGroup V := isUniformAddGroup_coverInducedCompactPicture p P hp τ
  let : T2Space V := t2Space_coverInducedCompactPicture p P hp τ
  let : PolynormableSpace ℝ V := polynormableSpace_coverInducedCompactPicture p P hp τ
  let : ContinuousSMul ℂ V := continuousSMul_inducedFamilyCompactPicture p P hp τ
  let : CompleteSpace V := completeSpace_coverInducedCompactPicture p P hp τ hτ
  exact hasWeakIntegral_compactAverage (continuous_inducedFamilyCompactAction p P hp τ) ψ v

omit [T2Space K] in
include hτ in
theorem inducedFamilyCompactToLp_average (ψ : C(K, ℂ)) (v : V) :
    j (inducedFamilyCompactAverage p P hp τ μ ψ v) = A ψ (j v) := by
  have hw := (hasWeakIntegral_inducedFamilyCompactAverage p P hp τ hτ μ ψ v).map j
  have hAct (k : K) : j (σ k v) = compactLeftRegular μ k (j v) :=
    inducedFamilyCompactToLp_action p P hp τ μ k v
  simp only [map_smul, hAct] at hw
  refine hw.unique (fun ℓ => ?_)
  rw [compactLeftRegularAverage_apply]
  have hi := integrable_smul_compactLeftRegular μ ψ (j v)
  exact ⟨ℓ.integrable_comp hi, (ℓ.integral_comp_comm hi).symm⟩

omit [T2Space K] [SecondCountableTopology K] [μ.IsHaarMeasure] in
include hτ in
theorem inducedFamilyCompactAverage_mem (S : Submodule ℂ V) (hS : IsClosed (S : Set V))
    (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (ψ : C(K, ℂ)) {v : V} (hv : v ∈ S) :
    inducedFamilyCompactAverage p P hp τ μ ψ v ∈ S := by
  let : UniformSpace V := coverInducedCompactUniformSpace p P hp τ
  let : IsUniformAddGroup V := isUniformAddGroup_coverInducedCompactPicture p P hp τ
  let : PolynormableSpace ℝ V := polynormableSpace_coverInducedCompactPicture p P hp τ
  let : ContinuousSMul ℂ V := continuousSMul_inducedFamilyCompactPicture p P hp τ
  exact (hasWeakIntegral_inducedFamilyCompactAverage p P hp τ hτ μ ψ v).mem_of_ae_mem
    S hS (Filter.Eventually.of_forall fun k => S.smul_mem _ (hSσ k v hv))

/-- The closure in compact Haar `L²` of a subspace of smooth compact picture
vectors. -/
def inducedFamilyCompactHaarClosure (S : Submodule ℂ V) : Submodule ℂ H :=
  (S.map (j).toLinearMap).topologicalClosure

omit [T2Space K] in
include hτ in
theorem compactLeftRegularAverage_mem_inducedFamilyCompactHaarClosure (S : Submodule ℂ V)
    (hS : IsClosed (S : Set V)) (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (ψ : C(K, ℂ))
    {h : H} (hh : h ∈ inducedFamilyCompactHaarClosure p P hp τ μ S) :
    A ψ h ∈ inducedFamilyCompactHaarClosure p P hp τ μ S := by
  have hmaps : MapsTo (A ψ) (S.map (j).toLinearMap : Set H) (S.map (j).toLinearMap : Set H) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨inducedFamilyCompactAverage p P hp τ μ ψ v,
      inducedFamilyCompactAverage_mem p P hp τ hτ μ S hS hSσ ψ hv, ?_⟩
    exact inducedFamilyCompactToLp_average p P hp τ hτ μ ψ v
  exact (hmaps.closure (A ψ).continuous) hh

variable (hP : IsMinimalParabolicPair P)

omit [CompleteSpace W] [T2Space K] in
theorem inducedFamilyCompactHaarClosure_le_minimalCompactHaar (S : Submodule ℂ V) :
    inducedFamilyCompactHaarClosure p P hp τ μ S ≤ minimalCompactHaar p P hP τ μ := by
  apply closure_minimal _ (isClosed_minimalCompactHaar p P hP τ μ)
  rintro _ ⟨v, -, rfl⟩
  exact inducedFamilyCompactToLp_mem_minimalCompactHaar p P hp hP τ μ v

local notation "D" => inducedFamilyCompactHaarClosure p P hp τ μ ⊤

include hτ hP in
private theorem exists_smooth_haar_average (ψ : C(K, ℂ))
    (hψ : IsSmoothAlong (R.compactOneParameter p) ψ) (h : D) :
    ∃ v : V, j v = A ψ (h : H) := by
  let f := R.coverCompactL2AverageRepresentative p μ hp ψ [] (h : H)
  have hf : ContinuousMap.toLp 2 μ ℂ f = A ψ (h : H) :=
    R.toLp_coverCompactL2AverageRepresentative p μ hp ψ hψ [] (h : H)
  have hcov : ContinuousMap.toLp 2 μ ℂ f ∈ minimalCompactHaar p P hP τ μ := by
    rw [hf]
    apply inducedFamilyCompactHaarClosure_le_minimalCompactHaar p P hp τ μ hP ⊤
    exact compactLeftRegularAverage_mem_inducedFamilyCompactHaarClosure p P hp τ hτ μ ⊤
      isClosed_univ (fun _ _ _ => Submodule.mem_top) ψ h.property
  obtain ⟨v, hv⟩ := exists_inducedFamilyCompactToLp_eq_of_minimal p P hp hP τ μ f
    (R.isSmoothAlong_coverCompactL2AverageRepresentative p μ hp ψ hψ (h : H)) hcov
  exact ⟨v, hv.trans hf⟩

/-- A smooth weight gives a continuous lift of its Haar average from the
closure of the compact picture into the smooth compact picture. -/
def inducedFamilyCompactHaarAverage (ψ : C(K, ℂ))
    (hψ : IsSmoothAlong (R.compactOneParameter p) ψ) :
    {L : D →L[ℂ] V // ∀ h : D, j (L h) = A ψ (h : H)} := by
  let : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : UniformSpace V := coverInducedCompactUniformSpace p P hp τ
  let : IsUniformAddGroup V := isUniformAddGroup_coverInducedCompactPicture p P hp τ
  let : PolynormableSpace ℝ V := polynormableSpace_coverInducedCompactPicture p P hp τ
  let : ContinuousSMul ℂ V := continuousSMul_inducedFamilyCompactPicture p P hp τ
  let : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology V := firstCountableTopology_coverInducedCompactPicture p P hp τ
  let : CompleteSpace V := completeSpace_coverInducedCompactPicture p P hp τ hτ
  exact frechetClosedGraphLift ((A ψ).comp (D).subtypeL) j
    (inducedFamilyCompactToLp_injective p P hp τ μ)
    (exists_smooth_haar_average p P hp τ hτ μ hP ψ hψ)

end Langlands.Archimedean
