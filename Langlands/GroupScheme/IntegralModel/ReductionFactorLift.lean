import Langlands.GroupScheme.IntegralModel.OrderedCellPullback

/-! # Lifting an integral factor from a prescribed residue image -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R]
    [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {N N₀ : IntegralModel R K G}

/-- Let a smooth refined model map to a coarse model by a homomorphism extending the
identity, and assume its integral points contain the first congruence subgroup of the
coarse model. An integral section of the coarse model lifts to the refined model if its
reduction lies in the residue image of the transition. -/
theorem exists_integralSection_lift_of_mem_reductionRange
    (τ : N.Hom N₀ (𝟙 G)) (hN : N.IsSmooth)
    (hker : N₀.congruenceSubgroupAt 1 ≤ N.integralPoints)
    (y : N₀.integralSections)
    (hy : N₀.reduction y ∈ (rationalPoints.map τ.specialFibreMap).range) :
    ∃ x : N.integralSections, x ≫ τ.hom.hom.hom = y := by
  obtain ⟨v, hv⟩ := hy
  obtain ⟨w, rfl⟩ := N.reduction_surjective hN v
  let w₀ := rationalPoints.map τ.hom w
  have hw₀ : N₀.reduction w₀ = N₀.reduction y :=
    (τ.reduction_naturality w).trans hv
  let correction := y * w₀⁻¹
  have hred : N₀.reduction correction = 1 := by
    change N₀.reduction (y * w₀⁻¹) = 1
    rw [map_mul, map_inv, hw₀, mul_inv_cancel]
  have hmem : N₀.integralPointMap correction ∈ N₀.congruenceSubgroupAt 1 := by
    rw [N₀.congruenceSubgroupAt_one]
    exact ⟨correction, hred, rfl⟩
  obtain ⟨z, hz⟩ := hker hmem
  have hnatural (s : N.integralSections) :
      N₀.integralPointMap (rationalPoints.map τ.hom s) = N.integralPointMap s := by
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
      τ.integralPointMap_naturality s
  refine ⟨z * w, N₀.integralPointMap_injective ?_⟩
  change N₀.integralPointMap (rationalPoints.map τ.hom (z * w)) = N₀.integralPointMap y
  rw [hnatural, map_mul, hz, ← hnatural]
  change N₀.integralPointMap (y * w₀⁻¹) * N₀.integralPointMap w₀ = _
  rw [← map_mul, inv_mul_cancel_right]

end Langlands.GroupScheme.IntegralModel
