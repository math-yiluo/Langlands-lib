import Langlands.Geometry.Building.MetricRealizationStatement
import Langlands.Geometry.Building.ValuationBuildingOrbitContinuity
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof

/-! # Restricting the metric to the fixed building -/

noncomputable section

universe u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The pullback of a complete NPC metric along an equivariant identification
with the common fixed locus of a family of isometries is a metric realization. -/
theorem exists_metricRealization_pullback_of_fixed (B : ValuationBuildingData G)
    (hB : B.HasBoundedOpenStabilizers) {Y H J : Type*}
    [MetricSpace Y] [CompleteSpace Y] [Group H] [MulAction H Y] [IsIsometricSMul H Y]
    (hY : IsNonpositivelyCurved Y) (θ : rationalPoints G →* H) (ρ : J → Y → Y)
    (hρ : ∀ j, Isometry (ρ j)) (emb : B.ReducedBuilding → Y) (hinj : Function.Injective emb)
    (heq : ∀ (g : rationalPoints G) x, emb (g • x) = θ g • emb x)
    (hrange : Set.range emb = {y | ∀ j, ρ j y = y}) :
    ∃ R : B.MetricRealization, ∀ x y, (letI := R.metric; dist x y) = dist (emb x) (emb y) := by
  let metric := MetricSpace.induced emb hinj ‹MetricSpace Y›
  let := metric
  have hiso : Isometry emb := MetricSpace.isometry_induced emb hinj
  have hclosed : IsClosed (Set.range emb) := by
    rw [hrange]
    have hset : {y | ∀ j : J, ρ j y = y} =
        ⋂ j : J, {y | ρ j y = y} := by
      ext y
      simp
    rw [hset]
    exact isClosed_iInter fun σ => isClosed_eq (hρ σ).continuous continuous_id
  let : CompleteSpace (B.ReducedBuilding) :=
    (completeSpace_iff_isComplete_range hiso.isUniformInducing).2 hclosed.isComplete
  let : IsIsometricSMul (rationalPoints G) (B.ReducedBuilding) :=
    ⟨fun g => Isometry.of_dist_eq fun x y => by
      change dist (emb (g • x)) (emb (g • y)) = dist (emb x) (emb y)
      rw [heq, heq, dist_smul]⟩
  have hnpc : IsNonpositivelyCurved (B.ReducedBuilding) := by
    intro x y
    obtain ⟨m, hm⟩ := hY (emb x) (emb y)
    have hmem (z : B.ReducedBuilding) : emb z ∈ {y | ∀ j : J, ρ j y = y} :=
      hrange ▸ Set.mem_range_self z
    have hfixed : ∀ j : J, ρ j m = m := by
      intro σ
      symm
      apply eq_of_dist_eq_of_dist_add_eq hY (x := emb x) (y := emb y)
      · calc
          dist (emb x) m = dist (ρ σ (emb x)) (ρ σ m) := ((hρ σ).dist_eq _ _).symm
          _ = dist (emb x) (ρ σ m) := congrArg (dist · (ρ σ m)) (hmem x σ)
      · calc
          dist m (emb y) = dist (ρ σ m) (ρ σ (emb y)) := ((hρ σ).dist_eq _ _).symm
          _ = dist (ρ σ m) (emb y) := congrArg (dist (ρ σ m)) (hmem y σ)
      · rw [hm.dist_left, dist_comm m, hm.dist_right]
        ring
    have hmid : m ∈ {y | ∀ j : J, ρ j y = y} := hfixed
    obtain ⟨z, hz⟩ : m ∈ Set.range emb := hrange.symm ▸ hmid
    exact ⟨z, fun w => by
      change 2 * dist (emb z) (emb w) ^ 2 + (1 / 2) * dist (emb x) (emb y) ^ 2 ≤
        dist (emb x) (emb w) ^ 2 + dist (emb y) (emb w) ^ 2
      rw [hz]
      exact hm (emb w)⟩
  refine ⟨{ nonpositivelyCurved := hnpc, continuous_orbit := ?_ }, fun _ _ => rfl⟩
  exact B.continuous_orbit_of_hasBoundedOpenStabilizers hB

end Langlands.Geometry.Building.ValuationBuildingData
