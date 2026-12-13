import Langlands.Representation.RealReductive.DerivedCentreCover
import Langlands.Representation.RealReductive.CartanDerivedLie
import Langlands.Representation.RealReductive.CompactCentreDerivedCartanProof
import Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G]

local notation "𝔡" => R.derivedReductive.lieAlgebra
local notation "𝔰" => R.centralReductive.lieAlgebra
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

omit [ConnectedSpace G] in
private theorem lie_le_of_restrict {H : Subgroup G} (S : RealReductiveGroup A H)
    (he : S.toUnits = R.toUnits.comp H.subtype) : S.lieAlgebra ≤ R.lieAlgebra := by
  let := moduleNormedRing A
  intro X hx
  rw [R.mem_lieAlgebra]
  intro t
  obtain ⟨g, hg⟩ := S.mem_lieAlgebra.mp hx t
  rw [he] at hg
  exact ⟨g, hg⟩

/-- The Lie algebra inclusion of the derived group. -/
def derivedInclusion : 𝔡 →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion (R.lie_le_of_restrict R.derivedReductive rfl)

theorem derivedInclusion_injective : Function.Injective R.derivedInclusion :=
  LieSubalgebra.inclusion_injective _

@[simp] theorem coe_derivedInclusion (X : 𝔡) : (R.derivedInclusion X : A) = X := rfl

/-- The derived Lie ideal is tangent to the commutator subgroup in its inherited structure. -/
theorem mem_derivedReductive_of_mem_derived {X : R.lieAlgebra}
    (hX : X ∈ LieAlgebra.derivedSeries ℝ R.lieAlgebra 1) : (X : A) ∈ 𝔡 := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := moduleNormedRing_completeSpace A
  obtain ⟨f, hf, hm, _, hd⟩ := R.derived_le_subgroupVelocities_commutator hX
  let S := R.derivedReductive
  let F : ℝ → S.toUnits.range := fun t => ⟨R.toUnits (f t), ⟨⟨_, hm t⟩, rfl⟩⟩
  have he : F 0 = 1 := Subtype.ext (by simp [F, hf])
  have hd' : HasDerivAt (fun t => ((F t : Aˣ) : A)) (X : A) 0 := hd
  have h := S.isExpLieAlgebra.inv_mul_fderiv_mem (Ψ := F) hd'.differentiableAt 1
  rw [hd'.hasFDerivAt.fderiv, he] at h
  simpa using! h

/-- Projection to the derived group's Lie algebra via the derived ideal. -/
def derivedProjection : R.lieAlgebra →ₗ⁅ℝ⁆ 𝔡 where
  toFun X := ⟨(R.derivedLieProjection X : R.lieAlgebra),
    R.mem_derivedReductive_of_mem_derived (R.derivedLieProjection X).2⟩
  map_add' X Y := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' c X := Subtype.ext (by simp only [map_smul]; rfl)
  map_lie' := by intro X Y; apply Subtype.ext; rw [LieHom.map_lie]; rfl

theorem derivedProjection_remainder (X : R.lieAlgebra) :
    X - R.derivedInclusion (R.derivedProjection X) ∈ 𝔷 :=
  R.sub_derivedLieProjection_mem_center X

theorem derivedProjection_inclusion : Function.LeftInverse R.derivedProjection R.derivedInclusion := by
  intro X
  have h : X - R.derivedProjection (R.derivedInclusion X) ∈ LieAlgebra.center ℝ 𝔡 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro Y
    apply R.derivedInclusion_injective
    rw [LieHom.map_lie, map_sub, map_zero]
    exact (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp
      (R.derivedProjection_remainder _) _
  have := connectedSpace_commutator (G := G)
  have := R.finite_center_commutator
  rw [R.derivedReductive.lieCenter_eq_bot_of_finite_center, LieSubmodule.mem_bot, sub_eq_zero] at h
  exact h.symm

theorem exp_derivedInclusion (X : 𝔡) :
    (R.derivedReductive.exp X : G) = R.exp (R.derivedInclusion X) := by
  let := moduleNormedRing A
  apply R.toUnits_injective
  apply Units.ext
  rw [← R.derivedReductive_toUnits, R.derivedReductive.coe_toUnits_exp, R.coe_toUnits_exp]
  rfl

theorem adjoint_derivedInclusion (d : commutator G) (X : 𝔡) :
    R.adjoint d (R.derivedInclusion X) = R.derivedInclusion (R.derivedReductive.adjoint d X) := by
  apply Subtype.ext
  rw [R.coe_adjoint_apply, R.coe_derivedInclusion, R.coe_derivedInclusion,
    R.derivedReductive.coe_adjoint_apply]
  rfl

/-- The Lie algebra inclusion of the connected centre. -/
def centralInclusion : 𝔰 →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion (R.lie_le_of_restrict R.centralReductive rfl)

omit [ConnectedSpace G] in
@[simp] theorem coe_centralInclusion (X : 𝔰) : (R.centralInclusion X : A) = X := rfl

omit [ConnectedSpace G] in
theorem exp_centralInclusion (X : 𝔰) :
    (R.centralReductive.exp X : G) = R.exp (R.centralInclusion X) := by
  let := moduleNormedRing A
  apply R.toUnits_injective
  apply Units.ext
  rw [← R.centralReductive_toUnits, R.centralReductive.coe_toUnits_exp, R.coe_toUnits_exp]
  rfl

omit [ConnectedSpace G] in
theorem centralInclusion_mem_center (X : 𝔰) : R.centralInclusion X ∈ 𝔷 := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  rw [LieModule.mem_maxTrivSubmodule]
  intro Y
  have hc (t : ℝ) : Commute (R.toUnits (R.exp (t • R.centralInclusion X)) : A) (Y : A) := by
    rw [← map_smul, ← R.exp_centralInclusion]
    exact R.commute_toUnits_of_mem_center
      (centreIdentityComponent_le_center (R.centralReductive.exp _).2) Y
  have hd := R.hasDerivAt_toUnits_exp_smul (R.centralInclusion X)
  have he := (hd.const_mul (Y : A)).unique ((funext fun t => (hc t).eq) ▸ hd.mul_const (Y : A))
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, ZeroMemClass.coe_zero,
    sub_eq_zero]
  exact he

theorem mem_centralReductive_of_mem_center {X : R.lieAlgebra} (hX : X ∈ 𝔷) : (X : A) ∈ 𝔰 := by
  let := moduleNormedRing A
  rw [R.centralReductive.mem_lieAlgebra]
  intro t
  exact ⟨⟨_, R.exp_lieCenter_mem ((𝔷).smul_mem t hX)⟩, R.coe_toUnits_exp (t • X)⟩

/-- The complementary projection, with values in the Lie algebra of the connected centre. -/
def centralProjection : R.lieAlgebra →ₗ[ℝ] 𝔰 :=
  (R.lieAlgebra.toSubmodule.subtype.comp (LinearMap.id -
    R.derivedInclusion.toLinearMap.comp R.derivedProjection.toLinearMap)).codRestrict _
      fun X => R.mem_centralReductive_of_mem_center (R.derivedProjection_remainder X)

theorem centralInclusion_projection (X : R.lieAlgebra) :
    R.centralInclusion (R.centralProjection X) = X - R.derivedInclusion (R.derivedProjection X) := rfl

theorem exp_derived_central (X : R.lieAlgebra) :
    derivedCentreMultiplication G (R.derivedReductive.exp (R.derivedProjection X),
      R.centralReductive.exp (R.centralProjection X)) = R.exp X := by
  rw [derivedCentreMultiplication_apply, R.exp_derivedInclusion, R.exp_centralInclusion,
    ← R.exp_add_of_commute (R.commute_of_mem_center (R.centralInclusion_mem_center _) _).symm,
    R.centralInclusion_projection, add_sub_cancel]

omit [ConnectedSpace G] in
/-- Exponentiation maps the Lie centre onto the connected centre. -/
theorem exp_lieCenter_surjective (z : centreIdentityComponent G) :
    ∃ X ∈ 𝔷, R.exp X = (z : G) := by
  have := connectedSpace_centreIdentityComponent (G := G)
  have hz : z ∈ Subgroup.closure (Set.range R.centralReductive.exp) :=
    R.centralReductive.connectedComponentOfOne_le_closure_range_exp
      (by rw [connectedComponentOfOne_eq_top]; trivial)
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨X,rfl⟩ := hz
    exact ⟨_, R.centralInclusion_mem_center X, (R.exp_centralInclusion X).symm⟩
  | one => exact ⟨0, (𝔷).zero_mem, R.exp_zero⟩
  | inv z _ ih =>
    obtain ⟨X,hX,e⟩ := ih
    exact ⟨-X, (𝔷).neg_mem hX, by rw [R.exp_neg, e]; rfl⟩
  | mul z w _ _ ih ih' =>
    obtain ⟨X,hX,e⟩ := ih
    obtain ⟨Y,hY,e'⟩ := ih'
    refine ⟨X + Y, (𝔷).add_mem hX hY, ?_⟩
    rw [R.exp_add_of_commute (R.commute_of_mem_center hX Y), e, e']
    rfl

open private mem_realKAlgebra_of_exp_smul from
  Langlands.Representation.RealReductive.CompactCentreDerivedCartanProof

variable (hc : IsCompact (Subgroup.center G : Set G))

include hc in
theorem mem_derivedReductive_of_mem_pSpace {X : R.lieAlgebra} (hX : X ∈ R.pSpace) :
    (X : A) ∈ 𝔡 := by
  let Y : A := R.derivedProjection X
  have hy : Y ∈ 𝔡 := (R.derivedProjection X).2
  have hk : X - R.derivedInclusion (R.derivedProjection X) ∈ R.realKAlgebra := by
    apply mem_realKAlgebra_of_exp_smul
    intro t
    exact R.center_le_maximalCompact_of_compact_center hc (centreIdentityComponent_le_center
      (R.exp_lieCenter_mem ((𝔷).smul_mem t (R.derivedProjection_remainder X))))
  have he : R.dagger ((X : A) - Y) = -((X : A) - Y) := R.mem_realKAlgebra.mp hk
  rw [map_sub, R.mem_pSpace.mp hX] at he
  have he' : (X : A) = (2 : ℝ)⁻¹ • (Y + R.dagger Y) := by
    rw [eq_inv_smul_iff₀ (by norm_num : (2 : ℝ) ≠ 0), two_smul]
    have heq : R.dagger Y = (X : A) - -((X : A) - Y) := by
      rw [← he, sub_sub_cancel]
    rw [heq]
    abel
  rw [he']
  exact (𝔡).smul_mem _ ((𝔡).add_mem hy (R.derivedReductive.dagger_mem_lieAlgebra hy))

/-- With compact centre the symmetric Lie subspaces coincide in the ambient algebra. -/
def derivedPSpaceEquiv (h : IsCompact (Subgroup.center G : Set G)) :
    R.derivedReductive.pSpace ≃ₗ[ℝ] R.pSpace where
  toFun X := ⟨R.derivedInclusion X, X.2⟩
  invFun X := ⟨⟨X.1, R.mem_derivedReductive_of_mem_pSpace h X.2⟩, X.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Langlands.RealReductive.RealReductiveGroup
