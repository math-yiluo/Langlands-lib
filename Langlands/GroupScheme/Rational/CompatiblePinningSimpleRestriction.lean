import Langlands.GroupScheme.Rational.CompatiblePinningRestriction
import Langlands.GroupScheme.Rational.AbsoluteRootRestriction
import Langlands.GroupScheme.Rational.FaceSimpleRootRestriction
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.Reductive.IntegralWeylVectorProperties
import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # A generic cocharacter adapted to a Galois-compatible pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.GroupScheme

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (D : GaloisCompatiblePinningData k K G)

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) D.torus

local instance instReducedPinning : D.pinning.rootDatum.IsReduced := D.pinning.isReduced
local instance instFintypeRootIndex : Fintype D.pinning.rootIndex := Fintype.ofFinite _
local instance instTorsionFreeCochar : Module.IsTorsionFree ℤ (cocharacterLattice D.pinning.torus) :=
  D.pinning.isSplitTorus.torsionFree_cocharacterLattice
local instance instTorsionFreeChar : Module.IsTorsionFree ℤ (characterLattice D.pinning.torus) :=
  (LinearMap.IsPerfPair.bijective_left D.pinning.rootDatum.toLinearMap).injective.moduleIsTorsionFree
    _ (fun r x => map_smul D.pinning.rootDatum.toLinearMap r x)
local instance instReducedFlip : D.pinning.rootDatum.flip.IsReduced :=
  RootPairing.instFlipIsReduced D.pinning.rootDatum

/-- The cocharacter `2ρ^∨` of the pinning, moved to the base-changed torus. -/
def doubleRhoCheckK : cocharacterLattice T_K :=
  cocharacterLattice.congr D.torusIso
    (Langlands.IntegralWeylVector.positiveRootSum D.pinning.rootDatum.flip
      D.pinning.base.flip)

set_option synthInstance.maxHeartbeats 200000 in
/-- Every simple root pairs to two with `2ρ^∨`. -/
theorem latticePairing_root_doubleRhoCheckK_simple (a : D.pinning.base.support) :
    latticePairing T_K (characterLattice.congr D.torusIso (D.pinning.rootDatum.root a))
      D.doubleRhoCheckK = 2 := by
  rw [doubleRhoCheckK, latticePairing_congr, ← D.pinning.isRootDatum.1]
  exact Langlands.IntegralWeylVector.pairing_positiveRootSum_simple D.pinning.rootDatum.flip
    D.pinning.base.flip a

set_option synthInstance.maxHeartbeats 200000 in
/-- Every Galois translate of a transported root pairs with `2ρ^∨` to twice its height. -/
theorem latticePairing_galois_root_doubleRhoCheckK [FiniteDimensional k K] (σ : K ≃ₐ[k] K)
    (r : D.pinning.rootIndex) :
    latticePairing T_K (characterLattice.galoisRepresentation k K D.torus σ
        (characterLattice.congr D.torusIso (D.pinning.rootDatum.root r))) D.doubleRhoCheckK =
      2 * D.pinning.base.height r := by
  obtain ⟨f, -, -, hf⟩ := D.pinning.base.exists_root_eq_sum_int r
  rw [RootPairing.Base.height_eq_sum hf]
  rw [hf, map_sum, map_sum, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, LinearMap.smul_apply]
  have h : characterLattice.galoisRepresentation k K D.torus σ
      (characterLattice.congr D.torusIso (D.pinning.rootDatum.root j)) =
        characterLattice.congr D.torusIso (D.pinning.rootDatum.root (D.action σ ⟨j, hj⟩)) :=
    (D.action_root σ ⟨j, hj⟩).symm
  rw [h, D.latticePairing_root_doubleRhoCheckK_simple, smul_eq_mul, mul_comm]

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} (t : S ⟶ D.torus)

local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) S
local notation "t_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange bK) t

set_option synthInstance.maxHeartbeats 200000 in
/-- **The adapted cocharacter.** For the largest split subtorus `t : S → T` there is a
cocharacter `ξ` of `S` whose pairing with the restriction of every root `r` of the pinning is
`|Aut(K/k)| · 2 · ht(r)`, the height taken for the base of the pinning. It is the descent of
the Galois orbit sum of `2ρ^∨`, factored through `S`. -/
theorem exists_adaptedCocharacter [FiniteDimensional k K] [IsGalois k K]
    [IsAffineHom D.torus.toGrp.X.hom]
    (hlarge : IsLargestSplitSubtorus (CommGroupScheme.groupHom t)) :
    ∃ ξ : cocharacterLattice S, ∀ (a : characterLattice S) (r : D.pinning.rootIndex),
      D.restrictMap t ≫ D.pinning.rootDatum.root r = characterLattice.baseChange bK S a →
      latticePairing S a ξ = Fintype.card (K ≃ₐ[k] K) * (2 * D.pinning.base.height r) := by
  classical
  set ν := D.doubleRhoCheckK
  obtain ⟨g, hg, -⟩ := hlarge.2 (Gm (Spec (CommRingCat.of k)))
    (CommGroupScheme.groupHom (CocharacterAveraging.descendedOrbitSum k K D.torus ν))
    isSplitTorus_gm
  let ξ : cocharacterLattice S := Additive.ofMul g
  have hξ : ξ ≫ t = CocharacterAveraging.descendedOrbitSum k K D.torus ν :=
    congrArg Additive.ofMul hg
  refine ⟨ξ, fun a r hr => ?_⟩
  have h1 : latticePairing S a ξ = latticePairing S_K (characterLattice.baseChange bK S a)
      (cocharacterLattice.baseChange bK S ξ) :=
    (latticePairing_baseChange bK S a ξ).symm
  have h2 : latticePairing S_K (t_K ≫ characterLattice.congr D.torusIso
        (D.pinning.rootDatum.root r)) (cocharacterLattice.baseChange bK S ξ) =
      latticePairing T_K (characterLattice.congr D.torusIso (D.pinning.rootDatum.root r))
        (cocharacterLattice.baseChange bK D.torus (ξ ≫ t)) := by
    rw [latticePairing_apply, latticePairing_apply, cocharacterLattice.baseChange_comp,
      Category.assoc]
  rw [h1, ← hr, D.restrictMap_comp_root, D.transportedRootDatum_root, h2, hξ,
    CocharacterAveraging.baseChange_descendedOrbitSum]
  change latticePairing T_K _ (∑ σ : K ≃ₐ[k] K, cocharacterLattice.galoisRepresentation k K
    D.torus σ ν) = _
  rw [map_sum, Finset.sum_congr rfl (fun σ _ =>
    (latticePairing_galoisRepresentation_right k K D.torus σ _ ν).trans
      (D.latticePairing_galois_root_doubleRhoCheckK σ⁻¹ r)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Simple relative roots of the adapted cocharacter.** For a maximal split torus
`t ≫ D.inclusion` whose centralizer is the torus of the pinning, there is a generic
cocharacter of `S` whose simple relative roots are restrictions of simple roots of the
pinning. -/
theorem exists_genericCocharacter_simple_restrict [FiniteDimensional k K] [IsGalois k K]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom D.torus.toGrp.X.hom]
    [LocallyOfFiniteType D.torus.toGrp.X.hom]
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus (T_K).toGrp)
    (hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom t ≫ D.inclusion))
    (hjc : IsClosedSubgroup D.inclusion)
    (hcent : (torusCentralizer (CommGroupScheme.groupHom t ≫ D.inclusion)).IsRepresentedBy
      D.inclusion) :
    ∃ ξ : cocharacterLattice S,
      IsGenericCocharacter (CommGroupScheme.groupHom t ≫ D.inclusion) ξ ∧
      ∀ b ∈ simpleRelativeRoots (CommGroupScheme.groupHom t ≫ D.inclusion) ξ,
        ∃ α : D.pinning.base.support,
          D.restrictMap t ≫ D.pinning.rootDatum.root α = characterLattice.baseChange bK S b := by
  classical
  have hlarge : IsLargestSplitSubtorus (CommGroupScheme.groupHom t) :=
    (hmax.of_comp hjc).isLargestSplitSubtorus
  obtain ⟨ξ, hξ⟩ := D.exists_adaptedCocharacter t hlarge
  have hlift : ∀ a ∈ relativeRoots (CommGroupScheme.groupHom t ≫ D.inclusion),
      ∃ r : D.pinning.rootIndex,
        D.restrictMap t ≫ D.pinning.rootDatum.root r = characterLattice.baseChange bK S a := by
    intro a ha
    obtain ⟨-, β, hβ, hβa⟩ :=
      (mem_roots_iff_exists_splittingField_restriction (K := K) hS hT t D.inclusion a).mp ha
    rw [← D.transportedRootDatum_isRootDatum.2.1] at hβ
    obtain ⟨r, rfl⟩ := hβ
    exact ⟨r, by rw [D.restrictMap_comp_root]; exact hβa⟩
  have hcard : 0 < Fintype.card (K ≃ₐ[k] K) := Fintype.card_pos
  refine ⟨ξ, fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨r, hr⟩ := hlift a ha
    rw [hξ a r hr]
    have := D.pinning.base.height_ne_zero r
    have hc : (Fintype.card (K ≃ₐ[k] K) : ℤ) ≠ 0 := by exact_mod_cast hcard.ne'
    exact mul_ne_zero hc (mul_ne_zero two_ne_zero this)
  · obtain ⟨⟨hbr, hbpos⟩, hbns⟩ := hb
    obtain ⟨r, hr⟩ := hlift b hbr
    have hpos : ∀ {c : characterLattice S} {m : D.pinning.rootIndex},
        D.restrictMap t ≫ D.pinning.rootDatum.root m = characterLattice.baseChange bK S c →
        (0 < latticePairing S c ξ ↔ 0 < D.pinning.base.height m) := by
      intro c m hcm
      rw [hξ c m hcm]
      have hc : (0 : ℤ) < Fintype.card (K ≃ₐ[k] K) := by exact_mod_cast hcard
      constructor
      · intro h
        by_contra h'
        push Not at h'
        nlinarith
      · intro h
        positivity
    have hrpos : D.pinning.base.IsPos r :=
      (RootPairing.Base.isPos_iff _).2 ((hpos hr).mp hbpos)
    by_cases hsupp : r ∈ D.pinning.base.support
    · exact ⟨⟨r, hsupp⟩, hr⟩
    exfalso
    obtain ⟨j, hj, hj'⟩ := hrpos.exists_mem_support_pos_pairingIn
    rw [D.pinning.rootDatum.zero_lt_pairingIn_iff'] at hj'
    have hij : r ≠ j := fun h => hsupp (h ▸ hj)
    obtain ⟨m, hm⟩ := D.pinning.rootDatum.root_sub_root_mem_of_pairingIn_pos hj' hij
    have hmh : D.pinning.base.height m = D.pinning.base.height r - 1 := by
      rw [D.pinning.base.height_sub hm, RootPairing.Base.height_one_of_mem_support hj]
    have hm0 := D.pinning.base.height_ne_zero m
    have hrh := (RootPairing.Base.isPos_iff _).1 hrpos
    obtain ⟨c, hc, hcr⟩ := D.exists_relativeRoot_restrict t hS hT hcent m
    obtain ⟨d, hd, hdr⟩ := D.exists_relativeRoot_restrict t hS hT hcent j
    have hbcd : b = c + d := by
      apply (characterLattice.baseChangeEquiv bK S hS).injective
      rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply, map_add,
        ← hr, ← hcr, ← hdr, ← Preadditive.comp_add, hm, sub_add_cancel]
    apply hbns
    refine ⟨c, ⟨hc, (hpos hcr).mpr (by omega)⟩, d, ⟨hd, (hpos hdr).mpr ?_⟩, hbcd⟩
    rw [RootPairing.Base.height_one_of_mem_support hj]
    norm_num

end GaloisCompatiblePinningData

end Langlands.GroupScheme
