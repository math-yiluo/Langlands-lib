import Langlands.Representation.Archimedean.CoverCompactFiniteBlock
import Langlands.Representation.Archimedean.CoverCompactFiniteCenter
import Langlands.Representation.Archimedean.CoverRayleighSystem

/-! # The compact contribution to the Rayleigh Laplacian -/

set_option maxHeartbeats 850000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R}

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "σ" => R.coverCompactFiniteKAction p hp π

variable {n : ℕ} {Y : Module.Basis (Fin n) ℝ R.lieAlgebra} {s : Fin n → ℝ}

variable (R p hp π Y s) in
/-- The weighted sum of compact squares subtracted from the negative Casimir
in the positive Laplacian formula. -/
def coverRayleighCompactCorrection : Module.End ℂ V :=
  ∑ i, ((1 - s i : ℝ) : ℂ) • (D (1 ⊗ₜ[ℝ] Y i) * D (1 ⊗ₜ[ℝ] Y i))

local notation "Δ" => R.coverRayleighLaplacian p hp π Y
local notation "B" => R.coverRayleighCompactCorrection p hp π Y s

theorem coverRayleighLaplacian_eq_neg_laplacian : Δ = -R.laplacian D Y := by
  simp only [coverRayleighLaplacian, coverRayleighOp, laplacian, smul_mul_smul_comm,
    Complex.I_mul_I]
  rw [← Finset.smul_sum]
  exact neg_one_smul ℂ (R.laplacian D Y)

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

include ν μ in
/-- In inner type the noncompact part is eliminated using the scalar Casimir. -/
theorem coverRayleighLaplacian_eq_scalar_sub (hR : R.IsInnerType)
    (hP : IsMinimalParabolicPair P) (hY : InfinitesimalBound.IsAdapted Y s) :
    ∃ c : ℂ, ∀ w : V, Δ w = c • w - B w := by
  have hd := fun i => R.dagger_eq_smul_of_adapted hY.adapted i
  have hz := R.casimir_mem_envelopingCenter hY.orthonormal (fun i => (hd i).1) (fun i => (hd i).2)
  obtain ⟨c, hc⟩ := coverCompactFinite_center_scalar (hp := hp) (π := π) ν μ hR hP _ hz
  refine ⟨-c, fun w => ?_⟩
  rw [coverRayleighLaplacian_eq_neg_laplacian, R.laplacian_eq_lift_casimir_add D Y s,
    R.lift_coverCompactFiniteLieAction p hp π, LinearMap.neg_apply, LinearMap.add_apply,
    hc, sub_eq_add_neg, neg_add]
  exact congrArg (fun u : V => u + -(B w)) (neg_smul c w).symm

omit [MeasurableSpace E] [BorelSpace E] in
private theorem correction_graph (hY : InfinitesimalBound.IsAdapted Y s)
    (T : Module.End ℂ V) (hT : ∀ k w, T (σ k w) = σ k (T w))
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hU : ∀ k w, w ∈ U → σ k w ∈ U)
    {w : V} (hw : w ∈ U) : B w ∈ U ∧ T (B w) = B (T w) := by
  simp only [coverRayleighCompactCorrection, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, map_sum, map_smul]
  constructor
  · refine Submodule.sum_mem _ fun i _ => ?_
    rcases hY.adapted i with ⟨hi, _⟩ | ⟨_, hi⟩
    · simp [hi]
    have h := coverCompactFiniteLieAction_graph T hT U hU hi hw
    exact U.smul_mem _ (coverCompactFiniteLieAction_graph T hT U hU hi h.1).1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases hY.adapted i with ⟨hi, _⟩ | ⟨_, hi⟩
    · simp [hi]
    have h := coverCompactFiniteLieAction_graph T hT U hU hi hw
    rw [(coverCompactFiniteLieAction_graph T hT U hU hi h.1).2, h.2]

include ν μ in
/-- A compact intertwiner and the Rayleigh Laplacian commute on a common
finite-dimensional invariant subspace through any given vector. -/
theorem exists_coverRayleighLaplacian_stable (hR : R.IsInnerType)
    (hP : IsMinimalParabolicPair P) (hY : InfinitesimalBound.IsAdapted Y s)
    (T : Module.End ℂ V) (hT : ∀ k w, T (σ k w) = σ k (T w)) (v : V) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧
      (∀ w ∈ U, T w ∈ U) ∧ (∀ w ∈ U, Δ w ∈ U) ∧ ∀ w ∈ U, T (Δ w) = Δ (T w) := by
  obtain ⟨U, hfin, hv, hK, hU⟩ := exists_coverCompactFinite_block ν μ v
  obtain ⟨c, hc⟩ := coverRayleighLaplacian_eq_scalar_sub (hp := hp) (π := π) ν μ hR hP hY
  refine ⟨U, hfin, hv, hU T hT, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hc]
    exact U.sub_mem (U.smul_mem _ hw) (correction_graph hY T hT U hK hw).1
  · rw [hc, hc, map_sub, map_smul, (correction_graph hY T hT U hK hw).2]

end Langlands.RealReductive.RealReductiveGroup
