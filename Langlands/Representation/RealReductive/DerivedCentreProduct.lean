import Langlands.Representation.RealReductive.DerivedCentreLie
import Langlands.Representation.RealReductive.CentralAdjoint
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

noncomputable section

set_option autoImplicit false

open Polynomial
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private nat_find_eq_add from Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G]

local notation "𝔡" => R.derivedReductive.lieAlgebra
local notation "𝔰" => R.centralReductive.lieAlgebra
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

/-- The Lie algebra is the sum of the derived group's Lie algebra and the centre. -/
def derivedCentreLieEquiv : (𝔡 × 𝔷) ≃ₗ[ℝ] R.lieAlgebra := by
  let f : (𝔡 × 𝔷) →ₗ[ℝ] R.lieAlgebra :=
    R.derivedInclusion.toLinearMap.coprod (𝔷).incl.toLinearMap
  apply LinearEquiv.ofBijective f
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨Y,Z⟩ h
    change R.derivedInclusion Y + Z.val = 0 at h
    have hy : Y ∈ LieAlgebra.center ℝ 𝔡 := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro U
      apply R.derivedInclusion_injective
      rw [LieHom.map_lie, eq_neg_of_add_eq_zero_left h, lie_neg, map_zero]
      rw [(LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp Z.2 _, neg_zero]
    have := connectedSpace_commutator (G := G)
    have := R.finite_center_commutator
    rw [R.derivedReductive.lieCenter_eq_bot_of_finite_center, LieSubmodule.mem_bot] at hy
    rw [hy, map_zero, zero_add] at h
    exact Prod.ext hy (Subtype.ext h)
  · intro Y
    exact ⟨(R.derivedProjection Y, ⟨_, R.derivedProjection_remainder Y⟩),
      add_sub_cancel _ _⟩

@[simp] theorem derivedCentreLieEquiv_apply (Y : 𝔡) (Z : 𝔷) :
    R.derivedCentreLieEquiv (Y,Z) = R.derivedInclusion Y + Z.val := rfl

theorem charpoly_adjoint_derivedCentreMultiplication (d : commutator G)
    (z : centreIdentityComponent G) :
    (R.adjoint (derivedCentreMultiplication G (d,z))).toLinearMap.charpoly =
      (R.derivedReductive.adjoint d).toLinearMap.charpoly * (X - 1) ^ Module.finrank ℝ 𝔷 := by
  rw [derivedCentreMultiplication_apply, map_mul,
    R.adjoint_eq_one_of_mem_center (centreIdentityComponent_le_center z.2), mul_one]
  have he : R.derivedCentreLieEquiv.symm.conj (R.adjoint d).toLinearMap =
      (R.derivedReductive.adjoint d).toLinearMap.prodMap (1 : 𝔷 →ₗ[ℝ] 𝔷) := by
    apply LinearMap.ext
    rintro ⟨Y, Z⟩
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    simp only [LinearEquiv.coe_coe, LinearMap.prodMap_apply, Module.End.one_apply,
      R.derivedCentreLieEquiv_apply, map_add, R.adjoint_derivedInclusion,
      R.adjoint_fixed_lieCenter d Z.2]
  rw [← LinearMap.charpoly_one, ← LinearMap.charpoly_prodMap, ← he, LinearEquiv.charpoly_conj]

theorem weylDiscriminant_derivedCentreMultiplication (d : commutator G)
    (z : centreIdentityComponent G) :
    R.weylDiscriminant (derivedCentreMultiplication G (d,z)) = R.derivedReductive.weylDiscriminant d := by
  classical
  have := connectedSpace_commutator (G := G)
  let n := Module.finrank ℝ 𝔷
  have h (u : commutator G) (v : centreIdentityComponent G) (j : ℕ) :
      R.weylDiscriminantCoefficients (derivedCentreMultiplication G (u,v)) j =
      if n ≤ j then R.derivedReductive.weylDiscriminantCoefficients u (j - n) else 0 := by
    unfold weylDiscriminantCoefficients
    rw [R.charpoly_adjoint_derivedCentreMultiplication, mul_comp, pow_comp, sub_comp,
      X_comp, one_comp, map_one, add_sub_cancel_right, coeff_mul_X_pow']
  have h1 (j : ℕ) : (∃ g ∈ connectedComponent (1 : G),
      R.weylDiscriminantCoefficients g (j+n) ≠ 0) ↔
      ∃ u ∈ connectedComponent (1 : commutator G),
        R.derivedReductive.weylDiscriminantCoefficients u j ≠ 0 := by
    simp only [PreconnectedSpace.connectedComponent_eq_univ, Set.mem_univ, true_and]
    constructor
    · rintro ⟨g,hg⟩
      obtain ⟨⟨u,v⟩, rfl⟩ := R.surjective_derivedCentreMultiplication g
      rw [h, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel] at hg
      exact ⟨u,hg⟩
    · rintro ⟨u,hu⟩
      exact ⟨derivedCentreMultiplication G (u,1), by
        rw [h, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]; exact hu⟩
  have h2 (j : ℕ) (hj : j < n) : ¬∃ g ∈ connectedComponent (1 : G),
      R.weylDiscriminantCoefficients g j ≠ 0 := by
    rintro ⟨g,_,hg⟩
    obtain ⟨⟨u,v⟩, rfl⟩ := R.surjective_derivedCentreMultiplication g
    rw [h, ite_eq_right (Nat.not_le.mpr hj)] at hg
    exact hg rfl
  unfold weylDiscriminant
  rw [nat_find_eq_add _ _ n h1 h2, h, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

section Smooth

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

omit [ConnectedSpace G] in
private theorem smoothExp : letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp := by
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG

private local instance : ChartedSpace 𝔰 (centreIdentityComponent G) := R.centralReductive.expChartedSpace
private local instance : ChartedSpace 𝔡 (commutator G) := R.derivedReductive.expChartedSpace
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

omit [ConnectedSpace G] in
theorem smooth_centralReductive_character (χ : centreIdentityComponent G →* ℂˣ) (hχ : Continuous χ) :
    ContMDiff 𝓘(ℝ, 𝔰) 𝓘(ℝ, ℂ) ∞ (fun z => (χ z : ℂ)) := by
  let S := R.centralReductive
  have h : ContDiff ℝ ∞ (fun Y : 𝔰 => (χ (S.exp Y) : ℂ)) := by
    apply contDiff_of_continuous_of_map_add (Units.continuous_val.comp (hχ.comp S.continuous_exp))
    · simp
    · intro Y Z
      have hm : Commute (Y : A) (Z : A) :=
        R.commute_of_mem_center (R.centralInclusion_mem_center Y) (R.centralInclusion Z)
      simp only [Function.comp_apply, S.exp_add_of_commute hm, map_mul, Units.val_mul]
  intro z
  rw [R.centralReductive.contMDiffAt_iff_contDiffAt_mul_exp]
  simp only [map_mul, Units.val_mul]
  exact (contDiff_const.mul h).contDiffAt

theorem smooth_derivedCentre_descent (f : G → ℂ)
    (hf : ContMDiff (𝓘(ℝ, 𝔡).prod 𝓘(ℝ, 𝔰)) 𝓘(ℝ, ℂ) ∞ (f ∘ derivedCentreMultiplication G)) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := by
  let := R.derivedReductive.lieGroup ∞
  let := R.centralReductive.lieGroup ∞
  intro g
  obtain ⟨⟨d,z⟩, rfl⟩ := R.surjective_derivedCentreMultiplication g
  rw [R.contMDiffAt_iff_contDiffAt_mul_exp]
  have hd : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, 𝔡) ∞
      (fun X => d * R.derivedReductive.exp (R.derivedProjection X)) :=
    contMDiff_const.mul (R.derivedReductive.smoothExp.comp
      R.derivedProjection.toLinearMap.toContinuousLinearMap.contDiff.contMDiff)
  have hz : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, 𝔰) ∞
      (fun X => z * R.centralReductive.exp (R.centralProjection X)) :=
    contMDiff_const.mul (R.centralReductive.smoothExp.comp
      R.centralProjection.toContinuousLinearMap.contDiff.contMDiff)
  have he (X : R.lieAlgebra) := map_mul (derivedCentreMultiplication G) (d,z)
    (R.derivedReductive.exp (R.derivedProjection X), R.centralReductive.exp (R.centralProjection X))
  simp only [R.exp_derived_central] at he
  simp_rw [← he]
  exact (hf.comp (hd.prodMk hz)).contDiff.contDiffAt

end Smooth

/-- The finite central product with its Lie maps, exponential charts and Haar measures. -/
def derivedCentreProduct (hc : IsCompact (Subgroup.center G : Set G)) :
    CompactCentreDerivedProduct R where
  derivedGroup := R.derivedReductive
  centralTorus := R.centralReductive
  derived_toUnits := rfl
  central_toUnits := rfl
  derived_connected := connectedSpace_commutator
  derived_semisimple := R.derivedReductive_semisimple
  derived_finite_center := Set.finite_coe_iff.mp R.finite_center_commutator
  torus_compact := compactSpace_centreIdentityComponent hc
  finiteCentralCover := R.finiteCentralCover_derivedCentreMultiplication
  target_zeroGroup := R.zeroGroup_eq_top_of_compact_center hc
  derived_zeroGroup := R.derivedReductive_zeroGroup
  target_lieSplitComponent := R.lieSplitComponent_eq_bot_of_compact_center hc
  derived_lieSplitComponent := R.derivedReductive_lieSplitComponent
  maximalCompact_image := R.maximalCompact_image_derivedCentreMultiplication hc
  lieInclusion := R.derivedInclusion
  lieProjection := R.derivedProjection
  projection_inclusion := R.derivedProjection_inclusion
  central_remainder := R.derivedProjection_remainder
  central_fixed := fun g _ => R.adjoint_fixed_lieCenter g
  exp_inclusion := R.exp_derivedInclusion
  exp_center_mem := fun _ => R.exp_lieCenter_mem
  exp_center_surjective := R.exp_lieCenter_surjective
  pSpace_equiv := R.derivedPSpaceEquiv hc
  regular_iff := fun d z => by
    unfold IsRegular
    rw [R.weylDiscriminant_derivedCentreMultiplication]
  smooth_descent := R.smooth_derivedCentre_descent
  smooth_torus_character := R.smooth_centralReductive_character
  haar_product := by
    intro _ _ _ _ _ _ μ hμ
    exact R.haar_product_derivedCentreSliceHom hc μ

end Langlands.RealReductive.RealReductiveGroup
