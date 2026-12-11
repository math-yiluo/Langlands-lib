import Langlands.Representation.Archimedean.CoverCompactL2SmoothMap
import Langlands.Representation.Archimedean.CoverInducedCompactHaarSubspace
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Orthogonal projection in the minimal smooth compact picture -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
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
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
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
local notation "D" => inducedFamilyCompactHaarClosure p P hp τ μ

/-- Orthogonal projection onto the Haar closure of a subspace of the smooth
compact picture. -/
def inducedFamilyCompactHaarStarProjection (S : Submodule ℂ V) : H →L[ℂ] H := by
  let : CompleteSpace (D S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (D S).starProjection

local notation "proj" => inducedFamilyCompactHaarStarProjection p P hp τ μ

omit [CompleteSpace W] [T2Space K] [IsProbabilityMeasure μ] in
private theorem compactLeftRegular_mapsTo_haarClosure (S : Submodule ℂ V)
    (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (k : K) :
    MapsTo (compactLeftRegular («V» := W) μ k) (D S : Set H) (D S : Set H) := by
  let Z := S.map (j).toLinearMap
  have hclosed : IsClosed (D S : Set H) := Submodule.isClosed_topologicalClosure Z
  change closure (Z : Set H) ⊆ (compactLeftRegular («V» := W) μ k) ⁻¹' (D S : Set H)
  apply closure_minimal _ (hclosed.preimage (compactLeftRegular («V» := W) μ k).continuous)
  rintro _ ⟨v, hv, rfl⟩
  change compactLeftRegular μ k (j v) ∈ D S
  rw [← inducedFamilyCompactToLp_action p P hp τ μ k v]
  exact Submodule.le_topologicalClosure _ ⟨σ k v, hSσ k v hv, rfl⟩

omit [T2Space K] [IsProbabilityMeasure μ] in
private theorem inducedFamilyCompactHaarStarProjection_commutes (S : Submodule ℂ V)
    (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (k : K) (z : H) :
    proj S (compactLeftRegular μ k z) = compactLeftRegular μ k (proj S z) := by
  let : CompleteSpace (D S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have h := commute_starProjection_compactLeftRegular μ (D S)
    (fun k _ hz => compactLeftRegular_mapsTo_haarClosure p P hp τ μ S hSσ k hz) k
  exact congrArg (fun L : H →L[ℂ] H => L z) h.eq

omit [T2Space K] [IsProbabilityMeasure μ] in
private theorem inducedFamilyCompactHaarStarProjection_mem (S : Submodule ℂ V) (z : H) :
    proj S z ∈ D S := by
  let : CompleteSpace (D S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (D S).starProjection_apply_mem z

omit [T2Space K] [IsProbabilityMeasure μ] in
private theorem inducedFamilyCompactHaarStarProjection_eq_self (S : Submodule ℂ V)
    {z : H} (hz : z ∈ D S) : proj S z = z := by
  let : CompleteSpace (D S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (D S).starProjection_eq_self_iff.mpr hz

variable (hP : IsMinimalParabolicPair P)

include hP in
private theorem exists_inducedFamilyCompactToLp_eq_haarProjection (S : Submodule ℂ V)
    (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (v : V) :
    ∃ w : V, j w = proj S (j v) := by
  let u := inducedFamilyCompactRightWord p P hp τ [] v
  have hu : IsSmoothAlong (R.compactOneParameter p) u := by
    have he : (u : K → W) = (inducedFamilyToCompactSmooth p hp P τ v).val :=
      funext (inducedFamilyCompactRightWord_nil_apply p P hp τ v)
    rw [he]
    exact (inducedFamilyToCompactSmooth p hp P τ v).property.1
  let f := R.coverCompactL2SmoothMap p μ hp (proj S) u
  have hT := inducedFamilyCompactHaarStarProjection_commutes p P hp τ μ S hSσ
  have hf : ContinuousMap.toLp 2 μ ℂ f = proj S (j v) :=
    R.toLp_coverCompactL2SmoothMap p μ hp (proj S) hT u hu
  have hcov : ContinuousMap.toLp 2 μ ℂ f ∈ minimalCompactHaar p P hP τ μ := by
    rw [hf]
    exact inducedFamilyCompactHaarClosure_le_minimalCompactHaar p P hp τ μ hP S
      (inducedFamilyCompactHaarStarProjection_mem p P hp τ μ S (j v))
  obtain ⟨w, hw⟩ := exists_inducedFamilyCompactToLp_eq_of_minimal p P hp hP τ μ f
    (R.isSmoothAlong_coverCompactL2SmoothMap p μ hp (proj S) hT u hu) hcov
  exact ⟨w, hw.trans hf⟩

/-- In the minimal smooth compact picture, Haar orthogonal projection onto
the closure of a closed compact-invariant subspace gives a continuous
retraction onto the smooth subspace. -/
def inducedFamilyCompactHaarRetraction (S : Submodule ℂ V)
    (hS : IsClosed (S : Set V)) (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) :
    {L : V →L[ℂ] S // (∀ v, j (L v : V) = proj S (j v)) ∧ ∀ s : S, L (s : V) = s} := by
  let : UniformSpace V := coverInducedCompactUniformSpace p P hp τ
  let : IsUniformAddGroup V := isUniformAddGroup_coverInducedCompactPicture p P hp τ
  let : T2Space V := t2Space_coverInducedCompactPicture p P hp τ
  let : PolynormableSpace ℝ V := polynormableSpace_coverInducedCompactPicture p P hp τ
  let : ContinuousSMul ℂ V := continuousSMul_inducedFamilyCompactPicture p P hp τ
  let : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology V := firstCountableTopology_coverInducedCompactPicture p P hp τ
  let : CompleteSpace V := completeSpace_coverInducedCompactPicture p P hp τ hτ
  let : IsCompletelyMetrizableSpace V := isCompletelyMetrizableSpace_coverInducedCompactPicture
    p P hp τ hτ
  let L := frechetClosedGraphLift ((proj S).comp j) j
    (inducedFamilyCompactToLp_injective p P hp τ μ)
    (exists_inducedFamilyCompactToLp_eq_haarProjection p P hp τ μ hP S hSσ)
  have hmem (v : V) : L.val v ∈ S := by
    apply (inducedFamilyCompactToLp_mem_haarClosure_iff p hp P τ hτ μ hP S hS hSσ _).mp
    rw [L.property v]
    exact inducedFamilyCompactHaarStarProjection_mem p P hp τ μ S (j v)
  refine ⟨L.val.codRestrict S hmem, L.property, fun s => Subtype.ext ?_⟩
  apply inducedFamilyCompactToLp_injective p P hp τ μ
  change j (L.val (s : V)) = j (s : V)
  rw [L.property]
  apply inducedFamilyCompactHaarStarProjection_eq_self
  exact (inducedFamilyCompactToLp_mem_haarClosure_iff p hp P τ hτ μ hP S hS hSσ _).mpr s.property

/-- The retraction commutes with the compact action after inclusion into the
smooth compact picture. -/
theorem inducedFamilyCompactHaarRetraction_commutes (S : Submodule ℂ V)
    (hS : IsClosed (S : Set V)) (hSσ : ∀ k : K, ∀ v ∈ S, σ k v ∈ S) (k : K) (v : V) :
    let r := inducedFamilyCompactHaarRetraction p P hp τ hτ μ hP S hS hSσ
    (r.val (σ k v) : V) = σ k (r.val v : V) := by
  intro r
  apply inducedFamilyCompactToLp_injective p P hp τ μ
  calc
    j (r.val (σ k v) : V) = proj S (j (σ k v)) := r.property.1 _
    _ = proj S (compactLeftRegular μ k (j v)) :=
      congrArg (proj S) (inducedFamilyCompactToLp_action p P hp τ μ k v)
    _ = compactLeftRegular μ k (proj S (j v)) :=
      inducedFamilyCompactHaarStarProjection_commutes p P hp τ μ S hSσ k (j v)
    _ = j (σ k (r.val v : V)) := by
      rw [← r.property.1 v]
      exact (inducedFamilyCompactToLp_action p P hp τ μ k (r.val v : V)).symm

end Langlands.Archimedean
