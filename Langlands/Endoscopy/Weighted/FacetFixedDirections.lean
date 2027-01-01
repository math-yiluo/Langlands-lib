import Langlands.Geometry.Building.ZeroFixerNormalizerReduction
import Langlands.Geometry.Building.NormalizerApartmentActionKernel

/-! # Lifting an affine Weyl action with prescribed fixed directions -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

local notation "dir" => fun ν : cocharacterLattice P.S =>
  (Submodule.Quotient.mk ((1 : ℝ) ⊗ₜ[ℤ] ν) : TranslationSpace P.i)

/-- Test the common annihilator of a family of cocharacters at one point. The point can
be chosen fixed by every affine transformation fixing the base point and these directions. -/
private theorem exists_direction_test (x : P.Apartment) (L : Set (cocharacterLattice P.S)) :
    ∃ z : P.Apartment,
      (∀ e : P.Apartment ≃ᵃ[ℝ] P.Apartment, e x = x →
        (∀ ν ∈ L, e (dir ν +ᵥ x) = dir ν +ᵥ x) → e z = z) ∧
      ∀ ψ ∈ P.affineRoots, ψ z = 0 → ψ x = 0 ∧
        ∀ ν ∈ L, ψ.linear (dir ν) = 0 := by
  classical
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hfin := P.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots P.i
  let : Finite (relativeRoots P.i) := hfin.to_subtype
  let bad := {a : relativeRoots P.i // ∃ ν ∈ L, rootForm P.i a (dir ν) ≠ 0}
  choose f hf hne using (fun a : bad => a.property)
  let s := Set.range (fun a : bad => dir (f a) +ᵥ x)
  have hs : (insert x s).Finite := (Set.finite_range _).insert x
  have hΨ := P.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
    P.hasOppositeFactorPairs
  obtain ⟨z, hz, hgen⟩ := AffineRootSystem.exists_generic_point hΨ hs.toFinset
    (hs.toFinset_nonempty.2 ⟨x, Set.mem_insert _ _⟩)
  refine ⟨z, fun e hex he => hz e ?_, ?_⟩
  · intro y hy
    rcases hs.mem_toFinset.1 hy with rfl | ⟨a, rfl⟩
    · exact hex
    · exact he _ (hf a)
  · intro ψ hψ hzψ
    have h := fun y hy => hgen ψ hψ hzψ y (hs.mem_toFinset.2 hy)
    have hx := h x (Set.mem_insert _ _)
    refine ⟨hx, fun ν hν => ?_⟩
    obtain ⟨a, ha, -⟩ := P.apartment.affineRoots_subset_extendedAffineRoots hψ
    rw [ha]
    by_contra hν'
    let b : bad := ⟨a, ν, hν, hν'⟩
    have hb := h (dir (f b) +ᵥ x) (Set.mem_insert_of_mem _ (show dir (f b) +ᵥ x ∈ s from ⟨b, rfl⟩))
    rw [AffineMap.map_vadd, hx, vadd_eq_add, add_zero, ha] at hb
    exact hne b hb

/-- Lift a wall reflection through the base point by a product of three elements
in the filtrations of opposite roots that annihilate the given cocharacters. -/
private theorem lift_direction_reflection (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (L : Set (cocharacterLattice P.S)) (H : Subgroup (rationalPoints G))
    (hH : ∀ a ∈ relativeRoots P.i, (∀ ν ∈ L, latticePairing P.S a ν = 0) →
      P.filtration x a 0 ≤ H)
    {ψ : P.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ P.affineRoots) (hx : ψ x = 0)
    (hL : ∀ ν ∈ L, ψ.linear (dir ν) = 0)
    {w : TranslationSpace P.i} (hw : AffineRootSystem.IsCoroot P.affineRoots ψ w) :
    ∃ m : normalizerPoints P.i, m.val ∈ H ∧
      P.apartment.normalizerAffineEquiv m = AffineRootSystem.affineReflection ψ hw.1 := by
  obtain ⟨a, ha, hne⟩ := P.apartment.affineRoots_subset_extendedAffineRoots hψ
  obtain ⟨g, hg, hng⟩ : ∃ g ∈ P.affineRootGroup a ψ,
      g ∉ P.apartment.affineRootGroupPlus a ψ := by
    by_contra! hsub
    exact hne (le_antisymm (P.apartment.affineRootGroupPlus_le a ψ) hsub)
  obtain ⟨hga, hg1, heq⟩ := P.reflectionFunctional_eq_of_mem_diff ha hg hng
  obtain ⟨p, hp⟩ := P.hasOppositeFactorPairs a a.2 g hga hg1
  have hneg := P.neg_mem_relativeRoots_of_hasOppositeFactorPairs P.hasOppositeFactorPairs a
  obtain ⟨hp1, hp2⟩ := P.oppositeFactors_mem_neg_affineRootGroup hga hg1 hp heq
  have hpair : ∀ ν ∈ L, latticePairing P.S a.val ν = 0 := by
    intro ν hν
    have h := hL ν hν
    rw [ha, rootForm_mk, eval_tmul, one_mul] at h
    exact_mod_cast h
  have hpos : g ∈ H := by
    apply hH _ a.property hpair
    have h := Subgroup.mem_iInf.1 hg x
    rwa [hx] at h
  have hminus : P.affineRootGroup (-a.val) (-ψ) ≤ H := by
    intro q hq
    apply hH _ hneg (fun ν hν => by rw [map_neg, LinearMap.neg_apply, hpair ν hν, neg_zero])
    have h := Subgroup.mem_iInf.1 hq x
    rwa [AffineMap.coe_neg, Pi.neg_apply, hx, neg_zero] at h
  refine ⟨P.reflectionElement hp, ?_, ?_⟩
  · rw [ValuationBuildingData.coe_reflectionElement]
    exact H.mul_mem (H.mul_mem (hminus hp1) hpos) (hminus hp2)
  · subst heq
    exact P.normalizerAffineEquiv_reflectionElement_eq_of_isCoroot hP hga hg1 hp hw

/-- If an affine Weyl action fixes `x` and the directions in `L`, then its relative Weyl
class has a representative in any subgroup containing the depth-zero root filtrations
at `x` for roots annihilating `L`. -/
theorem exists_weylAction_eq_of_fixed_directions (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (L : Set (cocharacterLattice P.S)) (H : Subgroup (rationalPoints G))
    (hH : ∀ a ∈ relativeRoots P.i, (∀ ν ∈ L, latticePairing P.S a ν = 0) →
      P.filtration x a 0 ≤ H)
    (n : normalizerPoints P.i)
    (hnW : P.apartment.normalizerAffineEquiv n ∈ AffineRootSystem.affineWeylGroup P.affineRoots)
    (hx : P.apartment.normalizerAffineEquiv n x = x)
    (hL : ∀ ν ∈ L, P.apartment.normalizerAffineEquiv n (dir ν +ᵥ x) = dir ν +ᵥ x) :
    ∃ m : normalizerPoints P.i, m.val ∈ H ∧ weylAction P.i m = weylAction P.i n := by
  obtain ⟨z, hz, hgen⟩ := P.exists_direction_test x L
  have hΨ := P.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
    P.hasOppositeFactorPairs
  have hcl := AffineRootSystem.mem_closure_pointReflections_of_apply_eq hΨ
    ⟨P.apartment.normalizerAffineEquiv n, hnW⟩ (hz (P.apartment.normalizerAffineEquiv n) hx hL)
  have hle : Subgroup.closure (AffineRootSystem.pointReflections P.affineRoots z) ≤
      (H.subgroupOf (normalizerPoints P.i)).map P.apartment.normalizerAffineEquiv := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨ψ, hψ, hψz, w, hw, rfl⟩
    obtain ⟨hψx, hψL⟩ := hgen ψ hψ hψz
    obtain ⟨m, hm, he⟩ := P.lift_direction_reflection hP x L H hH hψ hψx hψL hw
    exact ⟨m, hm, he⟩
  obtain ⟨m, hm, he⟩ := hle hcl
  refine ⟨m, hm, ?_⟩
  have he' : P.apartment.normalizerAffineEquiv m = P.apartment.normalizerAffineEquiv n := he
  have hc := P.mem_centralizerPoints_of_normalizerAffineEquiv_eq_one (m⁻¹ * n)
    (by rw [map_mul, map_inv, he', inv_mul_cancel])
  have hw := (P.isMaximalSplitTorus.isSplitSubtorus.1.weylAction_eq_one_iff P.i (m⁻¹ * n)).2 hc
  rw [map_mul, map_inv] at hw
  exact inv_mul_eq_one.mp hw

end Langlands.Geometry.Building.ParahoricBuildingData
