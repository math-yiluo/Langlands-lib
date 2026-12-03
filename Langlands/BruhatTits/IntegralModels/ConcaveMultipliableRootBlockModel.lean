import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels

/-! # Multipliable root block models at two depths

Use the valued unitary presentation of a multipliable root to model the product
`U_{a,y,r} U_{2a,y,s}`. The two depths correspond to the ordinary unitary filtration
and the central factor in the unitary lattice presentation.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates

open SU3Root BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (P : ValuedUnitaryRootGroupCoordinates B a)

/-- The restriction of the unitary lattice model with ordinary depth `r` for `a`
and ordinary depth `s` for the extra central factor from `2a`. -/
abbrev twoDepthBlockModel (y : B.Apartment) (r s : ℝ) :
    IntegralModel (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
      P.weilGroup :=
  P.normalizedValuation_isRamified.canonicalWeilLatticeModel
    (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
    P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
    (2 * P.latticeDepth y (s / 2))

/-- The image of the integral points of the block model lies in the block
`U_{a,y,r} U_{2a,y,s}`. -/
private theorem twoDepthBlockModel_integralPoints_map_subset (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment)
    (r s : ℝ) :
    (((P.twoDepthBlockModel y r s).integralPoints.map
      (rationalPoints.map P.inclusion) : Subgroup (rationalPoints G)) : Set (rationalPoints G)) ⊆
      ((B.apartment.filtration y a r : Set (rationalPoints G)) *
        (B.apartment.filtration y (2 • (a : characterLattice B.S)) s : Set (rationalPoints G))) := by
  have hq := P.isRootSubgroup
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe,
    IsRamifiedQuadraticValuation.mem_integralPoints_canonicalWeilLatticeModel_iff,
    IsRamifiedQuadraticValuation.mem_filtrationProduct_iff] at hw
  obtain ⟨p, hp, z, hz0, hz, hpz⟩ := hw
  have hz0' : (P.pointsEquiv (P.pointsEquiv.symm z)).first = 0 := by
    rw [MulEquiv.apply_symm_apply]
    exact hz0
  refine ⟨rationalPoints.map P.inclusion (P.pointsEquiv.symm p),
    KPApartmentData.mem_filtration.mpr ⟨?_, ?_⟩,
    rationalPoints.map P.inclusion (P.pointsEquiv.symm z),
    KPApartmentData.mem_filtration.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (hq.pointsEquiv (Over.mk (𝟙 _)) _).property
  · rw [P.le_val_map_inclusion_iff, MulEquiv.apply_symm_apply]
    exact hp
  · exact (P.mem_rootGroupPoints_double_iff hP _).mpr hz0'
  · rw [P.le_val_double_iff hP h2 y s _ hz0', MulEquiv.apply_symm_apply]
    exact hz
  · change rationalPoints.map P.inclusion (P.pointsEquiv.symm p) *
        rationalPoints.map P.inclusion (P.pointsEquiv.symm z) = _
    rw [← map_mul (rationalPoints.map P.inclusion), ← map_mul P.pointsEquiv.symm, hpz,
      MulEquiv.symm_apply_apply]

/-- The block `U_{a,y,r} U_{2a,y,s}` lies in the image of the integral points of the block
model. -/
private theorem filtrationBlock_subset_twoDepthBlockModel_integralPoints_map (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment)
    (r s : ℝ) :
    ((B.apartment.filtration y a r : Set (rationalPoints G)) *
        (B.apartment.filtration y (2 • (a : characterLattice B.S)) s : Set (rationalPoints G))) ⊆
      (((P.twoDepthBlockModel y r s).integralPoints.map
      (rationalPoints.map P.inclusion) : Subgroup (rationalPoints G)) : Set (rationalPoints G)) := by
  have hq := P.isRootSubgroup
  intro g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := hg
  rw [SetLike.mem_coe]
  have hu' : u ∈ rootGroupPoints B.i (a : characterLattice B.S) ∧
      (r : WithTop ℝ) ≤ y.val (a : characterLattice B.S) u := hu
  have hv' : v ∈ rootGroupPoints B.i (2 • (a : characterLattice B.S)) ∧
      (s : WithTop ℝ) ≤ y.val (2 • (a : characterLattice B.S)) v := hv
  obtain ⟨hua, hur⟩ := hu'
  obtain ⟨hv2, hvr⟩ := hv'
  have hva : v ∈ rootGroupPoints B.i (a : characterLattice B.S) :=
    RelativeRoot.subgroup_nsmul_le B.i (a : characterLattice B.S)
      (show 0 < (2 : ℕ) by norm_num) _ hv2
  let w₁ : rationalPoints P.weilGroup := (hq.pointsEquiv (Over.mk (𝟙 _))).symm ⟨u, hua⟩
  have hw₁ : rationalPoints.map P.inclusion w₁ = u := hq.pointsEquiv_symm_comp ⟨u, hua⟩
  let w₂ : rationalPoints P.weilGroup := (hq.pointsEquiv (Over.mk (𝟙 _))).symm ⟨v, hva⟩
  have hw₂ : rationalPoints.map P.inclusion w₂ = v := hq.pointsEquiv_symm_comp ⟨v, hva⟩
  clear_value w₁ w₂
  subst hw₁ hw₂
  have h0 := (P.mem_rootGroupPoints_double_iff hP w₂).mp hv2
  have hmem : P.pointsEquiv.symm (P.pointsEquiv w₁ * P.pointsEquiv w₂) ∈
      (P.twoDepthBlockModel y r s).integralPoints := by
    rw [IsRamifiedQuadraticValuation.mem_integralPoints_canonicalWeilLatticeModel_iff,
      MulEquiv.apply_symm_apply, IsRamifiedQuadraticValuation.mem_filtrationProduct_iff]
    exact ⟨P.pointsEquiv w₁, (P.le_val_map_inclusion_iff y r w₁).mp hur, P.pointsEquiv w₂, h0,
      (P.le_val_double_iff hP h2 y s w₂ h0).mp hvr, rfl⟩
  change rationalPoints.map P.inclusion w₁ * rationalPoints.map P.inclusion w₂ ∈ _
  rw [← P.pointsEquiv.symm_apply_apply w₁, ← P.pointsEquiv.symm_apply_apply w₂,
    ← map_mul (rationalPoints.map P.inclusion), ← map_mul P.pointsEquiv.symm]
  exact P.map_inclusion_mem_map hmem

/-- **Integral points of the block model.** The image in `G(K)` is the block at depths `r` and `s`. -/
theorem twoDepthBlockModel_integralPoints_map (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment)
    (r s : ℝ) :
    (((P.twoDepthBlockModel y r s).integralPoints.map
      (rationalPoints.map P.inclusion) : Subgroup (rationalPoints G)) : Set (rationalPoints G)) =
      ((B.apartment.filtration y a r : Set (rationalPoints G)) *
        (B.apartment.filtration y (2 • (a : characterLattice B.S)) s : Set (rationalPoints G))) :=
  Set.Subset.antisymm (P.twoDepthBlockModel_integralPoints_map_subset hP h2 y r s)
    (P.filtrationBlock_subset_twoDepthBlockModel_integralPoints_map hP h2 y r s)

/-- For `s ≤ 2 * r`, the `n`-th congruence subgroup of the block model at depths `r, s`
is the integral-point subgroup of the block model at depths `r + n, s + n`. -/
theorem twoDepthBlockModel_congruenceSubgroupAt (y : B.Apartment) {r s : ℝ}
    (hrs : s ≤ 2 * r) (n : ℕ+) :
    (P.twoDepthBlockModel y r s).congruenceSubgroupAt n =
      (P.twoDepthBlockModel y (r + (n : ℕ)) (s + (n : ℕ))).integralPoints := by
  obtain ⟨ϖ, hϖ, hpow⟩ := IntegralModel.exists_valuationSubring_uniformizer
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
  have hϖ0 : (ϖ : inertiaFixedField F) ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  -- The prolonged valuation of `ϖ^k` on `E` is `k`.
  have hw : ∀ k : ℕ, FieldTheory.henselianSeparableAddValuation (MaximalUnramified.valuation F)
      (MaximalUnramified.valuationSubring_isHenselian F) P.base
      (algebraMap (inertiaFixedField F) P.base ((ϖ : inertiaFixedField F) ^ k)) =
        (((k : ℤ) : ℝ) : WithTop ℝ) := by
    intro k
    rw [FieldTheory.henselianSeparableAddValuation_base _ _ _ (pow_ne_zero k hϖ0), map_pow, hϖ,
      ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  -- The normalizing scale is an integer `m₁`.
  obtain ⟨m₁, t₁, ht₁, hm₁⟩ := (towerScale_spec (MaximalUnramified.valuation F)
    (MaximalUnramified.valuation_surjective F) (MaximalUnramified.valuationSubring_isHenselian F)
    P.base).1 (algebraMap (inertiaFixedField F) P.base (ϖ : inertiaFixedField F))
    ((map_ne_zero _).mpr hϖ0)
  have h1 := hw 1
  rw [pow_one, ht₁] at h1
  have ht1 : t₁ = 1 := by
    have h1' := WithTop.coe_eq_coe.mp h1
    simpa using h1'
  have hc : P.scale = m₁ := by
    rw [← hm₁, ht1, mul_one]
  -- The generator of `𝔪^n O_E` and its normalized valuation.
  let t : P.integers :=
    algebraMap (MaximalUnramified.valuation F).valuationSubring P.integers (ϖ ^ (n : ℕ))
  have hJ : ((IsLocalRing.maximalIdeal (MaximalUnramified.valuation F).valuationSubring) ^
      (n : ℕ)).map (algebraMap (MaximalUnramified.valuation F).valuationSubring P.integers) =
        Ideal.span {t} := by
    rw [hpow, Ideal.map_span, Set.image_singleton]
  have hE : algebraMap P.integers P.base t =
      algebraMap (inertiaFixedField F) P.base ((ϖ : inertiaFixedField F) ^ (n : ℕ)) := by
    change algebraMap (inertiaFixedField F) P.base
      (algebraMap (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
        (ϖ ^ (n : ℕ))) = _
    rw [map_pow]
    rfl
  have ht : P.normalizedValuation (algebraMap P.base P.extension (algebraMap P.integers P.base t)) =
      ((((m₁ * (n : ℕ) : ℤ)) : ℝ) : WithTop ℝ) := by
    rw [hE, towerNormalizedValuation_algebraMap, hw, scaleTop_coe]
    have hcn : P.scale * (((n : ℕ) : ℤ) : ℝ) = (((m₁ * (n : ℕ) : ℤ)) : ℝ) := by
      rw [hc, Int.cast_mul]
    exact congrArg (fun z : ℝ => (z : WithTop ℝ)) hcn
  -- Shifting the depths.
  have hs : 2 * P.latticeDepth y (s / 2) ≤ 2 * P.latticeDepth y r := by
    have := P.latticeDepth_mono y (show s / 2 ≤ r by linarith)
    linarith
  have hd1 : P.latticeDepth y r + (((m₁ * (n : ℕ) : ℤ)) : ℝ) =
      P.latticeDepth y (r + ((n : ℕ) : ℝ)) := by
    unfold latticeDepth
    push_cast
    linear_combination (-(((n : ℕ) : ℝ))) * hc
  have hd2 : 2 * P.latticeDepth y (s / 2) + (((m₁ * (n : ℕ) : ℤ)) : ℝ) =
      2 * P.latticeDepth y ((s + ((n : ℕ) : ℝ)) / 2) := by
    unfold latticeDepth
    push_cast
    linear_combination (-(((n : ℕ) : ℝ))) * hc
  rw [P.normalizedValuation_isRamified.congruenceSubgroupAt_canonicalWeilLatticeModel
    (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
    P.extension P.normalizedValuation_isValuationIntegers _ _ hs n t (m₁ * (n : ℕ)) hJ ht,
    hd1, hd2]

end Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates
