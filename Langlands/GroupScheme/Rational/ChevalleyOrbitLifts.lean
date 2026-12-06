import Langlands.GroupScheme.Rational.ChevalleyRootHeights
import Langlands.GroupScheme.Rational.EvenChainOrthogonalGaloisData
import Langlands.GroupScheme.Rational.PartnerOrbitSpecialUnitary
import Langlands.GroupScheme.Rational.TitsBraidProof
import Langlands.LinearAlgebra.RootDatumPairedPaths

/-! # Invariant products of the lifts over a simple-root orbit -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped BigOperators Function CategoryTheory.MonObj

namespace Langlands.GroupScheme

open LinearAlgebra.RootDatumPairedPaths LinearAlgebra.RootDatumOrbitPairs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace SplitPinning

variable {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] (p : SplitPinning H)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

private theorem titsBraidExponent_eq_orderOf (a b : p.base.support) :
    p.titsBraidExponent a b = orderOf (p.rootDatum.reflection a * p.rootDatum.reflection b) := by
  unfold titsBraidExponent
  rw [← orderOf_injective (relativeWeylCharacterAction p.inclusion)
    (p.isSplitTorus.relativeWeylCharacterAction_injective p.inclusion), map_mul]
  simp only [titsWeylProjection_titsNormalizerGenerator, relativeWeylCharacterAction_mk,
    weylAction_titsNormalizerPoint]

theorem titsNormalizerPoint_braid_three (a b : p.base.support)
    (hab : p.rootDatum.pairing a b = -1) (hba : p.rootDatum.pairing b a = -1) :
    p.titsNormalizerPoint a * p.titsNormalizerPoint b * p.titsNormalizerPoint a =
      p.titsNormalizerPoint b * p.titsNormalizerPoint a * p.titsNormalizerPoint b := by
  have hr : p.rootDatum.reflectionPerm a b = p.rootDatum.reflectionPerm b a := by
    apply p.rootDatum.root.injective
    simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, hab, hba,
      neg_one_smul, sub_neg_eq_add, add_comm]
  have hcube : (p.rootDatum.reflection a * p.rootDatum.reflection b) ^ 3 = 1 := by
    calc
      _ = (p.rootDatum.reflection a * p.rootDatum.reflection b * p.rootDatum.reflection a) *
          (p.rootDatum.reflection b * p.rootDatum.reflection a * p.rootDatum.reflection b) := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by
        rw [← p.rootDatum.reflection_reflectionPerm, ← p.rootDatum.reflection_reflectionPerm,
          hr, ← sq, p.rootDatum.reflection_sq]
  have hne : p.rootDatum.reflection a * p.rootDatum.reflection b ≠ 1 := by
    intro h
    have he : p.rootDatum.reflection a = p.rootDatum.reflection b :=
      (mul_eq_one_iff_eq_inv.mp h).trans (p.rootDatum.reflection_inv _)
    have hv := congrArg (fun f : characterLattice p.torus ≃ₗ[ℤ] characterLattice p.torus =>
      f (p.rootDatum.root b)) he
    simp only [RootPairing.reflection_apply_root, hba, RootPairing.pairing_same] at hv
    have hp := congrArg (p.rootDatum.coroot' b) hv
    simp only [map_sub, map_zsmul, smul_eq_mul, RootPairing.root_coroot'_eq_pairing,
      hab, RootPairing.pairing_same] at hp
    norm_num at hp
  have horder : p.titsBraidExponent a b = 3 := by
    rw [p.titsBraidExponent_eq_orderOf]
    exact ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hcube)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have h := (titsBraid K H p a b).2
  rw [horder] at h
  change p.titsNormalizerPoint b * (p.titsNormalizerPoint a * (p.titsNormalizerPoint b * 1)) =
    p.titsNormalizerPoint a * (p.titsNormalizerPoint b * (p.titsNormalizerPoint a * 1)) at h
  simpa only [mul_assoc, mul_one] using h.symm

end SplitPinning

private theorem signChange_singleReflection {J X Y : Type*} [Finite J]
    [AddCommGroup X] [AddCommGroup Y] (D : RootDatum J X Y) (b : D.Base) [D.IsReduced]
    {a α : J} (ha : a ∈ b.support) (hα : b.IsPos α)
    (hneg : ¬ b.IsPos (D.reflectionPerm a α)) : α = a := by
  by_contra h
  exact hneg (hα.reflectionPerm ha h)

private theorem signChange_tripleReflection {J X Y : Type*} [Finite J]
    [AddCommGroup X] [AddCommGroup Y] (D : RootDatum J X Y) (b : D.Base) [D.IsReduced]
    {a c α : J} (ha : a ∈ b.support) (hc : c ∈ b.support)
    (hac : D.pairing a c = -1) (hca : D.pairing c a = -1) (hα : b.IsPos α)
    (hneg : ¬ b.IsPos (D.reflectionPerm a (D.reflectionPerm c (D.reflectionPerm a α)))) :
    α = a ∨ α = c ∨ α = D.reflectionPerm a c := by
  by_contra! h
  have hsum : D.reflectionPerm c a = D.reflectionPerm a c := by
    apply D.root.injective
    simp only [D.root_reflectionPerm, D.reflection_apply_root, hac, hca, neg_one_smul,
      sub_neg_eq_add, add_comm]
  have hne₂ : D.reflectionPerm a α ≠ c := by
    intro he
    apply h.2.2
    simpa only [D.reflectionPerm_self] using congrArg (D.reflectionPerm a) he
  have hne₃ : D.reflectionPerm c (D.reflectionPerm a α) ≠ a := by
    intro he
    apply h.2.1
    simpa only [D.reflectionPerm_self, hsum] using
      congrArg (fun i => D.reflectionPerm a (D.reflectionPerm c i)) he
  exact hneg (((hα.reflectionPerm ha h.1).reflectionPerm hc hne₂).reflectionPerm ha hne₃)

private theorem reflectionPerm_reflectionPerm_apply {J X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] (D : RootDatum J X Y) (a c α : J) :
    D.reflectionPerm (D.reflectionPerm a c) α =
      D.reflectionPerm a (D.reflectionPerm c (D.reflectionPerm a α)) := by
  apply D.root.injective
  simp only [D.root_reflectionPerm, D.reflection_reflectionPerm, LinearEquiv.mul_apply]

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G)

private local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono

local notation "partnerOf" => partner P.action

private theorem partnerOf_involutive (a : P.pinning.base.support) :
    partnerOf (partnerOf a) = a := by
  classical
  by_cases ha : IsPaired P.action a
  · exact ha.partner_partner P.action_isPairingCompatible
  · simp [partner, ha]

private theorem partnerOf_galois (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) :
    partnerOf (P.action σ a) = P.action σ (partnerOf a) := by
  classical
  by_cases ha : IsPaired P.action a
  · exact ha.partner_apply P.action_isPairingCompatible σ
  · have hb := mt (isPaired_apply_iff (a := a) P.action_isPairingCompatible σ).mp ha
    simp [partner, ha, hb]

theorem pairing_partnerOf {a : P.pinning.base.support} (ha : partnerOf a ≠ a) :
    P.pinning.rootDatum.pairing a (partnerOf a) = -1 ∧
      P.pinning.rootDatum.pairing (partnerOf a) a = -1 := by
  classical
  have hp : IsPaired P.action a := by
    by_contra hn
    apply ha
    simp [partner, hn]
  exact hp.pairing_partner P.action_isPairingCompatible

private theorem commute_titsNormalizerPoint (a b : P.pinning.base.support) (hab : a ≠ b)
    (ho : P.pinning.rootDatum.IsOrthogonal a b) :
    Commute (P.pinning.titsNormalizerPoint a) (P.pinning.titsNormalizerPoint b) := by
  have hzero (c : P.pinning.base.support) :
      (P.rootMaps c).toRootParametrization.rationalPoint 0 = 1 := by
    let m := (P.rootMaps c).toRootParametrization
    apply mul_left_cancel (a := m.rationalPoint 0)
    rw [← m.rationalPoint_add, zero_add, mul_one]
  have he (c : P.pinning.base.support) : P.rationalRootFactor c 0 =
      (P.pinning.titsNormalizerPoint c : rationalPoints (GaloisPointComparison.baseChanged k K G)) := by
    unfold rationalRootFactor SplitPinning.titsNormalizerPoint SplitPinning.titsReflectionRepresentatives
    rw [P.pinning.normalizedSimpleRootParametrizations_eq P.rootMaps, hzero, one_mul]
    rfl
  have h := P.commute_rationalRootFactors a b hab ho 0 0
  rw [he, he] at h
  exact Subtype.ext h.eq

/-- The pinned lift of the longest element of the singleton or \(A_2\) block of a simple root. -/
def simpleBlockLift (a : P.pinning.base.support) : normalizerPoints P.pinning.inclusion := by
  classical
  exact if partnerOf a = a then P.pinning.titsNormalizerPoint a else
    P.pinning.titsNormalizerPoint a * P.pinning.titsNormalizerPoint (partnerOf a) *
      P.pinning.titsNormalizerPoint a

/-- The positive root whose reflection is the longest element of the block. -/
def simpleBlockRoot (a : P.pinning.base.support) : P.pinning.rootIndex := by
  classical
  exact if partnerOf a = a then (a : P.pinning.rootIndex) else
    P.pinning.rootDatum.reflectionPerm a (partnerOf a)

theorem root_simpleBlockRoot_of_ne {a : P.pinning.base.support} (ha : partnerOf a ≠ a) :
    P.pinning.rootDatum.root (P.simpleBlockRoot a) =
      P.pinning.rootDatum.root a + P.pinning.rootDatum.root (partnerOf a) := by
  classical
  simp [simpleBlockRoot, ha, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
    (P.pairing_partnerOf ha).2, add_comm]

theorem coroot_simpleBlockRoot_of_ne {a : P.pinning.base.support} (ha : partnerOf a ≠ a) :
    P.pinning.rootDatum.coroot (P.simpleBlockRoot a) =
      P.pinning.rootDatum.coroot a + P.pinning.rootDatum.coroot (partnerOf a) := by
  classical
  simp [simpleBlockRoot, ha, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
    (P.pairing_partnerOf ha).1, add_comm]

theorem weylAction_simpleBlockLift (a : P.pinning.base.support) :
    weylAction P.pinning.inclusion (P.simpleBlockLift a) =
      P.pinning.rootDatum.reflection (P.simpleBlockRoot a) := by
  classical
  by_cases ha : partnerOf a = a <;>
    simp [simpleBlockLift, simpleBlockRoot, ha, SplitPinning.weylAction_titsNormalizerPoint,
      RootPairing.reflection_reflectionPerm]

theorem simpleBlockLift_mem_titsNormalizer (a : P.pinning.base.support) :
    P.simpleBlockLift a ∈ P.pinning.titsNormalizer := by
  classical
  have h := P.pinning.titsNormalizerPoint_mem
  by_cases ha : partnerOf a = a
  · simpa only [simpleBlockLift, ite_eq_left ha] using h a
  · simpa only [simpleBlockLift, ite_eq_right ha] using
      P.pinning.titsNormalizer.mul_mem (P.pinning.titsNormalizer.mul_mem (h a) (h (partnerOf a))) (h a)

private theorem simpleBlockLift_partnerOf (a : P.pinning.base.support) :
    P.simpleBlockLift (partnerOf a) = P.simpleBlockLift a := by
  classical
  by_cases ha : partnerOf a = a
  · rw [ha]
  · have hp := P.pairing_partnerOf ha
    simp only [simpleBlockLift, ite_eq_right ha, P.partnerOf_involutive a,
      ite_eq_right (Ne.symm ha)]
    exact (P.pinning.titsNormalizerPoint_braid_three a (partnerOf a) hp.1 hp.2).symm

private theorem simpleBlockLift_galois (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) :
    P.pinningNormalizerGaloisAut σ (P.simpleBlockLift a) = P.simpleBlockLift (P.action σ a) := by
  classical
  by_cases ha : partnerOf a = a
  · have hb : partnerOf (P.action σ a) = P.action σ a := by rw [P.partnerOf_galois, ha]
    simp [simpleBlockLift, ha, hb, P.pinningNormalizerGaloisAut_titsNormalizerPoint]
  · have hb : partnerOf (P.action σ a) ≠ P.action σ a := by
      rw [P.partnerOf_galois]
      exact fun h => ha ((P.action σ).injective h)
    simp [simpleBlockLift, ha, P.partnerOf_galois,
      P.pinningNormalizerGaloisAut_titsNormalizerPoint]

private def simpleBlock (a : P.pinning.base.support) : Finset P.pinning.base.support := by
  classical
  exact {a, partnerOf a}

private theorem mem_simpleBlock {a b : P.pinning.base.support} :
    b ∈ P.simpleBlock a ↔ b = a ∨ b = partnerOf a := by
  classical
  simp [simpleBlock]

private theorem simpleBlock_partnerOf (a : P.pinning.base.support) :
    P.simpleBlock (partnerOf a) = P.simpleBlock a := by
  ext c
  rw [P.mem_simpleBlock, P.mem_simpleBlock, P.partnerOf_involutive]
  exact or_comm

private theorem simpleBlock_eq_of_mem {a b : P.pinning.base.support}
    (h : b ∈ P.simpleBlock a) : P.simpleBlock b = P.simpleBlock a := by
  rcases P.mem_simpleBlock.mp h with rfl | rfl
  · rfl
  · exact P.simpleBlock_partnerOf a

private theorem simpleBlockLift_eq_of_mem {a b : P.pinning.base.support}
    (h : b ∈ P.simpleBlock a) : P.simpleBlockLift b = P.simpleBlockLift a := by
  rcases P.mem_simpleBlock.mp h with rfl | rfl
  · rfl
  · exact P.simpleBlockLift_partnerOf a

theorem exists_action_eq_partnerOf (a : P.pinning.base.support) :
    ∃ σ, P.action σ a = partnerOf a := by
  classical
  by_cases h : IsPaired P.action a
  · obtain ⟨σ, hσ, -, -⟩ := h.exists_eq_partner
    exact ⟨σ, hσ⟩
  · exact ⟨1, by simp [partner, h]⟩

/-- The singleton and adjacent pairs in a simple-root Galois orbit. -/
def orbitBlocks (a : P.pinning.base.support) : Finset (Finset P.pinning.base.support) := by
  classical
  exact (Finset.univ.filter fun b => ∃ σ, P.action σ a = b).image P.simpleBlock

private theorem mem_orbitBlocks {a : P.pinning.base.support} {B : Finset P.pinning.base.support} :
    B ∈ P.orbitBlocks a ↔
      ∃ b, (∃ σ, P.action σ a = b) ∧ P.simpleBlock b = B := by
  classical
  simp [orbitBlocks]

/-- A chosen simple root in a block of the orbit. -/
def orbitBlockRep {a : P.pinning.base.support} (B : P.orbitBlocks a) :
    P.pinning.base.support :=
  (P.mem_orbitBlocks.mp B.property).choose

theorem orbitBlockRep_in_orbit {a : P.pinning.base.support} (B : P.orbitBlocks a) :
    ∃ σ, P.action σ a = P.orbitBlockRep B :=
  (P.mem_orbitBlocks.mp B.property).choose_spec.1

theorem orbitBlocks_nonempty (a : P.pinning.base.support) : (P.orbitBlocks a).Nonempty :=
  ⟨P.simpleBlock a, P.mem_orbitBlocks.mpr ⟨a, ⟨1, by simp⟩, rfl⟩⟩

private theorem simpleBlock_orbitBlockRep {a : P.pinning.base.support} (B : P.orbitBlocks a) :
    P.simpleBlock (P.orbitBlockRep B) = B.val :=
  (P.mem_orbitBlocks.mp B.property).choose_spec.2

private theorem mem_orbit_of_mem_block {a : P.pinning.base.support} (B : P.orbitBlocks a)
    {b : P.pinning.base.support} (hb : b ∈ B.val) : ∃ σ, P.action σ a = b := by
  rw [← P.simpleBlock_orbitBlockRep B] at hb
  rcases P.mem_simpleBlock.mp hb with rfl | rfl
  · exact P.orbitBlockRep_in_orbit B
  · obtain ⟨σ, hσ⟩ := P.orbitBlockRep_in_orbit B
    obtain ⟨τ, hτ⟩ := P.exists_action_eq_partnerOf (P.orbitBlockRep B)
    exact ⟨τ * σ, by simpa only [map_mul, Equiv.Perm.mul_apply, hσ] using hτ⟩

private theorem isOrthogonal_of_mem_distinct_orbitBlocks {a : P.pinning.base.support}
    {B C : P.orbitBlocks a} (hBC : B ≠ C) {b c : P.pinning.base.support}
    (hb : b ∈ B.val) (hc : c ∈ C.val) : P.pinning.rootDatum.IsOrthogonal b c := by
  have hB : P.simpleBlock b = B.val := by
    rw [← P.simpleBlock_orbitBlockRep B] at hb ⊢
    exact P.simpleBlock_eq_of_mem hb
  have hC : P.simpleBlock c = C.val := by
    rw [← P.simpleBlock_orbitBlockRep C] at hc ⊢
    exact P.simpleBlock_eq_of_mem hc
  have hne : c ∉ P.simpleBlock b := fun h =>
    hBC (Subtype.ext (hB.symm.trans ((P.simpleBlock_eq_of_mem h).symm.trans hC)))
  obtain ⟨σ, hσ⟩ := P.mem_orbit_of_mem_block B hb
  obtain ⟨τ, hτ⟩ := P.mem_orbit_of_mem_block C hc
  have hγ : P.action (τ * σ⁻¹) b = c := by
    rw [← hσ, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, hτ]
  have hcb : c ≠ b := fun h => hne (P.mem_simpleBlock.mpr (Or.inl h))
  by_contra ho
  have hγne : P.action (τ * σ⁻¹) b ≠ b := by rwa [hγ]
  have hγo : ¬ P.pinning.rootDatum.IsOrthogonal b (P.action (τ * σ⁻¹) b) := by rwa [hγ]
  have hp : IsPaired P.action b := ⟨τ * σ⁻¹, hγne, hγo⟩
  have he := hp.eq_partner P.action_isPairingCompatible hγne hγo
  exact hne (P.mem_simpleBlock.mpr (Or.inr (hγ.symm.trans he)))

private theorem orbitBlockRep_mem {a : P.pinning.base.support} (B : P.orbitBlocks a) :
    P.orbitBlockRep B ∈ B.val := by
  rw [← P.simpleBlock_orbitBlockRep B]
  exact P.mem_simpleBlock.mpr (Or.inl rfl)

private theorem orbitBlockRep_partner_mem {a : P.pinning.base.support} (B : P.orbitBlocks a) :
    partnerOf (P.orbitBlockRep B) ∈ B.val := by
  rw [← P.simpleBlock_orbitBlockRep B]
  exact P.mem_simpleBlock.mpr (Or.inr rfl)

private theorem commute_simpleBlockLift {a : P.pinning.base.support}
    {B C : P.orbitBlocks a} (hBC : B ≠ C) :
    Commute (P.simpleBlockLift (P.orbitBlockRep B)) (P.simpleBlockLift (P.orbitBlockRep C)) := by
  classical
  have h (b c : P.pinning.base.support) (hb : b ∈ B.val) (hc : c ∈ C.val) :
      Commute (P.pinning.titsNormalizerPoint b) (P.pinning.titsNormalizerPoint c) := by
    have ho := P.isOrthogonal_of_mem_distinct_orbitBlocks hBC hb hc
    refine P.commute_titsNormalizerPoint b c (fun he => ?_) ho
    subst c
    have hz : (2 : ℤ) = 0 := by simpa only [RootPairing.pairing_same] using ho.1
    norm_num at hz
  have hh := h _ _ (P.orbitBlockRep_mem B) (P.orbitBlockRep_mem C)
  have hp := h _ _ (P.orbitBlockRep_mem B) (P.orbitBlockRep_partner_mem C)
  have ph := h _ _ (P.orbitBlockRep_partner_mem B) (P.orbitBlockRep_mem C)
  have pp := h _ _ (P.orbitBlockRep_partner_mem B) (P.orbitBlockRep_partner_mem C)
  unfold simpleBlockLift
  split_ifs
  · exact hh
  · exact (hh.mul_right hp).mul_right hh
  · exact (hh.mul_left ph).mul_left hh
  · exact ((hh.mul_right hp).mul_right hh).mul_left
      ((ph.mul_right pp).mul_right ph) |>.mul_left ((hh.mul_right hp).mul_right hh)

/-- The product of longest-element lifts in a finite collection of blocks of one orbit. -/
def orbitBlockProduct {a : P.pinning.base.support} (s : Finset (P.orbitBlocks a)) :
    normalizerPoints P.pinning.inclusion :=
  s.noncommProd (fun B => P.simpleBlockLift (P.orbitBlockRep B))
    (fun _ _ _ _ h => P.commute_simpleBlockLift h)

@[simp] theorem orbitBlockProduct_empty {a : P.pinning.base.support} :
    P.orbitBlockProduct (∅ : Finset (P.orbitBlocks a)) = 1 := by
  simp [orbitBlockProduct]

theorem orbitBlockProduct_insert {a : P.pinning.base.support} [DecidableEq (P.orbitBlocks a)]
    (B : P.orbitBlocks a) (s : Finset (P.orbitBlocks a)) (h : B ∉ s) :
    P.orbitBlockProduct (insert B s) = P.simpleBlockLift (P.orbitBlockRep B) *
      P.orbitBlockProduct s := by
  simp [orbitBlockProduct, h]

theorem orbitBlockProduct_mem_titsNormalizer {a : P.pinning.base.support}
    (s : Finset (P.orbitBlocks a)) : P.orbitBlockProduct s ∈ P.pinning.titsNormalizer := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [P.orbitBlockProduct_empty] using P.pinning.titsNormalizer.one_mem
  | insert B s h ih =>
      rw [P.orbitBlockProduct_insert B s h]
      exact P.pinning.titsNormalizer.mul_mem (P.simpleBlockLift_mem_titsNormalizer _) ih

private theorem finsetCongr_simpleBlock (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) :
    (P.action σ).finsetCongr (P.simpleBlock a) = P.simpleBlock (P.action σ a) := by
  classical
  simp [simpleBlock, P.partnerOf_galois]

private theorem finsetCongr_mem_orbitBlocks (σ : K ≃ₐ[k] K)
    {a : P.pinning.base.support} (B : Finset P.pinning.base.support) :
    B ∈ P.orbitBlocks a ↔ (P.action σ).finsetCongr B ∈ P.orbitBlocks a := by
  constructor
  · intro h
    obtain ⟨b, ⟨τ, rfl⟩, rfl⟩ := P.mem_orbitBlocks.mp h
    rw [P.finsetCongr_simpleBlock, P.mem_orbitBlocks]
    exact ⟨_, ⟨σ * τ, by simp [Equiv.Perm.mul_apply]⟩, rfl⟩
  · intro h
    obtain ⟨b, ⟨τ, rfl⟩, hb⟩ := P.mem_orbitBlocks.mp h
    rw [P.mem_orbitBlocks]
    refine ⟨P.action (σ⁻¹ * τ) a, ⟨_, rfl⟩, (P.action σ).finsetCongr.injective ?_⟩
    rw [P.finsetCongr_simpleBlock, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left, hb]

private def orbitBlockPerm {a : P.pinning.base.support} (σ : K ≃ₐ[k] K) :
    Equiv.Perm (P.orbitBlocks a) :=
  ((P.action σ).finsetCongr).subtypeEquiv (P.finsetCongr_mem_orbitBlocks σ)

private theorem simpleBlockLift_orbitBlockPerm {a : P.pinning.base.support}
    (σ : K ≃ₐ[k] K) (B : P.orbitBlocks a) :
    P.simpleBlockLift (P.orbitBlockRep (P.orbitBlockPerm σ B)) =
      P.pinningNormalizerGaloisAut σ (P.simpleBlockLift (P.orbitBlockRep B)) := by
  rw [P.simpleBlockLift_galois]
  apply P.simpleBlockLift_eq_of_mem
  rw [← P.finsetCongr_simpleBlock, P.simpleBlock_orbitBlockRep]
  exact P.orbitBlockRep_mem (P.orbitBlockPerm σ B)

/-- The pinned lift of the longest element of an entire simple-root orbit. -/
def orbitLift (a : P.pinning.base.support) : normalizerPoints P.pinning.inclusion :=
  P.orbitBlockProduct (Finset.univ : Finset (P.orbitBlocks a))

theorem orbitLift_mem_titsNormalizer (a : P.pinning.base.support) :
    P.orbitLift a ∈ P.pinning.titsNormalizer :=
  P.orbitBlockProduct_mem_titsNormalizer _

theorem orbitLift_galois (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) :
    P.pinningNormalizerGaloisAut σ (P.orbitLift a) = P.orbitLift a := by
  unfold orbitLift orbitBlockProduct
  rw [Finset.map_noncommProd]
  simp_rw [← P.simpleBlockLift_orbitBlockPerm σ]
  exact SplitPinning.noncommProd_univ_equiv (P.orbitBlockPerm σ)
    (fun B => P.simpleBlockLift (P.orbitBlockRep B)) _ _

theorem simpleBlockRoot_of_eq {a : P.pinning.base.support} (h : partnerOf a = a) :
    P.simpleBlockRoot a = a := by
  classical
  simp [simpleBlockRoot, h]

private theorem isOrthogonal_of_root_coroot_add {i j l m : P.pinning.rootIndex}
    (hr : P.pinning.rootDatum.root i = P.pinning.rootDatum.root j + P.pinning.rootDatum.root l)
    (hc : P.pinning.rootDatum.coroot i =
      P.pinning.rootDatum.coroot j + P.pinning.rootDatum.coroot l)
    (hjm : P.pinning.rootDatum.IsOrthogonal j m) (hlm : P.pinning.rootDatum.IsOrthogonal l m) :
    P.pinning.rootDatum.IsOrthogonal i m := by
  constructor
  · rw [RootPairing.pairing_eq_add_of_root_eq_add hr, hjm.1, hlm.1, add_zero]
  · change P.pinning.rootDatum.flip.pairing i m = 0
    rw [RootPairing.pairing_eq_add_of_root_eq_add (P := P.pinning.rootDatum.flip) hc,
      RootPairing.pairing_flip, RootPairing.pairing_flip, hjm.2, hlm.2, add_zero]

private theorem isOrthogonal_simpleBlockRoot_of_mem {a : P.pinning.base.support}
    {B C : P.orbitBlocks a} (hBC : B ≠ C) {c : P.pinning.base.support} (hc : c ∈ C.val) :
    P.pinning.rootDatum.IsOrthogonal (P.simpleBlockRoot (P.orbitBlockRep B)) c := by
  have h := P.isOrthogonal_of_mem_distinct_orbitBlocks hBC (P.orbitBlockRep_mem B) hc
  by_cases hB : partnerOf (P.orbitBlockRep B) = P.orbitBlockRep B
  · simpa only [P.simpleBlockRoot_of_eq hB] using h
  · exact P.isOrthogonal_of_root_coroot_add (P.root_simpleBlockRoot_of_ne hB)
      (P.coroot_simpleBlockRoot_of_ne hB) h
      (P.isOrthogonal_of_mem_distinct_orbitBlocks hBC (P.orbitBlockRep_partner_mem B) hc)

private theorem isOrthogonal_simpleBlockRoots {a : P.pinning.base.support}
    {B C : P.orbitBlocks a} (hBC : B ≠ C) :
    P.pinning.rootDatum.IsOrthogonal (P.simpleBlockRoot (P.orbitBlockRep B))
      (P.simpleBlockRoot (P.orbitBlockRep C)) := by
  have h := P.isOrthogonal_simpleBlockRoot_of_mem hBC (P.orbitBlockRep_mem C)
  by_cases hC : partnerOf (P.orbitBlockRep C) = P.orbitBlockRep C
  · simpa only [P.simpleBlockRoot_of_eq hC] using h
  · exact (P.isOrthogonal_of_root_coroot_add (P.root_simpleBlockRoot_of_ne hC)
      (P.coroot_simpleBlockRoot_of_ne hC) h.symm
      (P.isOrthogonal_simpleBlockRoot_of_mem hBC (P.orbitBlockRep_partner_mem C)).symm).symm

theorem weylAction_orbitBlockProduct_apply {a : P.pinning.base.support}
    (s : Finset (P.orbitBlocks a)) (v : characterLattice P.pinning.torus) :
    weylAction P.pinning.inclusion (P.orbitBlockProduct s) v =
      v - ∑ B ∈ s, P.pinning.rootDatum.coroot' (P.simpleBlockRoot (P.orbitBlockRep B)) v •
        P.pinning.rootDatum.root (P.simpleBlockRoot (P.orbitBlockRep B)) := by
  classical
  let r (B : P.orbitBlocks a) := P.simpleBlockRoot (P.orbitBlockRep B)
  change _ = v - ∑ B ∈ s, P.pinning.rootDatum.coroot' (r B) v • P.pinning.rootDatum.root (r B)
  induction s using Finset.induction_on with
  | empty => simp
  | insert B s hB ih =>
      rw [P.orbitBlockProduct_insert B s hB, map_mul, LinearEquiv.mul_apply,
        P.weylAction_simpleBlockLift, ih, Finset.sum_insert hB]
      let f := (P.pinning.rootDatum.reflection (r B)).toLinearMap
      change f (v - ∑ C ∈ s, P.pinning.rootDatum.coroot' (r C) v •
        P.pinning.rootDatum.root (r C)) = _
      rw [map_sub f, map_sum f]
      change P.pinning.rootDatum.reflection (r B) v -
        ∑ C ∈ s, P.pinning.rootDatum.reflection (r B)
          (P.pinning.rootDatum.coroot' (r C) v • P.pinning.rootDatum.root (r C)) = _
      have hs : ∑ C ∈ s, P.pinning.rootDatum.reflection (r B)
          (P.pinning.rootDatum.coroot' (r C) v • P.pinning.rootDatum.root (r C)) =
          ∑ C ∈ s, P.pinning.rootDatum.coroot' (r C) v • P.pinning.rootDatum.root (r C) := by
        apply Finset.sum_congr rfl
        intro C hC
        have hne : B ≠ C := fun h => hB (h ▸ hC)
        rw [LinearEquiv.map_smul, (P.isOrthogonal_simpleBlockRoots hne).reflection_apply_right]
      rw [hs, RootPairing.reflection_apply]
      abel

theorem weylAction_orbitLift_apply (a : P.pinning.base.support)
    (v : characterLattice P.pinning.torus) :
    weylAction P.pinning.inclusion (P.orbitLift a) v =
      v - ∑ B : P.orbitBlocks a,
        P.pinning.rootDatum.coroot' (P.simpleBlockRoot (P.orbitBlockRep B)) v •
          P.pinning.rootDatum.root (P.simpleBlockRoot (P.orbitBlockRep B)) :=
  P.weylAction_orbitBlockProduct_apply Finset.univ v

private theorem normalizerRootPerm_simpleBlockLift (a : P.pinning.base.support)
    (α : P.pinning.rootIndex) :
    P.pinning.normalizerRootPerm (P.simpleBlockLift a) α =
      P.pinning.rootDatum.reflectionPerm (P.simpleBlockRoot a) α := by
  apply P.pinning.rootDatum.root.injective
  rw [P.pinning.root_normalizerRootPerm, P.weylAction_simpleBlockLift,
    RootPairing.root_reflectionPerm]

theorem simpleBlockRoot_of_ne {a : P.pinning.base.support} (h : partnerOf a ≠ a) :
    P.simpleBlockRoot a = P.pinning.rootDatum.reflectionPerm a (partnerOf a) := by
  classical
  simp only [simpleBlockRoot, ite_eq_right h]

set_option maxHeartbeats 40000 in
private theorem signChange_simpleBlockLift (a : P.pinning.base.support)
    {α : P.pinning.rootIndex} (hα : P.pinning.base.IsPos α)
    (hneg : ¬ P.pinning.base.IsPos (P.pinning.normalizerRootPerm (P.simpleBlockLift a) α)) :
    α = a ∨ α = partnerOf a ∨ α = P.simpleBlockRoot a := by
  let : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  classical
  by_cases ha : partnerOf a = a
  · have hh : ¬ P.pinning.base.IsPos (P.pinning.rootDatum.reflectionPerm a α) := by
      rwa [P.normalizerRootPerm_simpleBlockLift, P.simpleBlockRoot_of_eq ha] at hneg
    exact Or.inl (signChange_singleReflection P.pinning.rootDatum P.pinning.base a.property hα hh)
  · have hh : ¬ P.pinning.base.IsPos (P.pinning.rootDatum.reflectionPerm a
        (P.pinning.rootDatum.reflectionPerm (partnerOf a)
          (P.pinning.rootDatum.reflectionPerm a α))) := by
      rwa [P.normalizerRootPerm_simpleBlockLift, P.simpleBlockRoot_of_ne ha,
        reflectionPerm_reflectionPerm_apply] at hneg
    rw [P.simpleBlockRoot_of_ne ha]
    exact signChange_tripleReflection P.pinning.rootDatum P.pinning.base a.property
      (partnerOf a).property (P.pairing_partnerOf ha).1 (P.pairing_partnerOf ha).2 hα hh

private theorem normalizerRootPerm_orbitBlockProduct_eq_self {a : P.pinning.base.support}
    (s : Finset (P.orbitBlocks a)) {α : P.pinning.rootIndex}
    (h : ∀ B ∈ s, P.pinning.rootDatum.IsOrthogonal α (P.simpleBlockRoot (P.orbitBlockRep B))) :
    P.pinning.normalizerRootPerm (P.orbitBlockProduct s) α = α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert B s hB ih =>
      rw [P.orbitBlockProduct_insert B s hB, map_mul, Equiv.Perm.mul_apply,
        ih (fun C hC => h C (Finset.mem_insert_of_mem hC)), P.normalizerRootPerm_simpleBlockLift]
      apply P.pinning.rootDatum.root.injective
      rw [RootPairing.root_reflectionPerm, (h B (Finset.mem_insert_self _ _)).reflection_apply_left]

private theorem signChange_orbitBlockProduct {a : P.pinning.base.support}
    (s : Finset (P.orbitBlocks a)) {α : P.pinning.rootIndex} (hα : P.pinning.base.IsPos α)
    (hneg : ¬ P.pinning.base.IsPos (P.pinning.normalizerRootPerm (P.orbitBlockProduct s) α)) :
    ∃ b : P.pinning.base.support, α = b ∨ α = P.simpleBlockRoot b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [P.orbitBlockProduct_empty, map_one, Equiv.Perm.one_apply] at hneg
      exact (hneg hα).elim
  | insert B s hB ih =>
      let β := P.pinning.normalizerRootPerm (P.orbitBlockProduct s) α
      by_cases hp : P.pinning.base.IsPos β
      · rw [P.orbitBlockProduct_insert B s hB, map_mul, Equiv.Perm.mul_apply] at hneg
        have he := P.signChange_simpleBlockLift (P.orbitBlockRep B) hp hneg
        have hfix := P.normalizerRootPerm_orbitBlockProduct_eq_self s (α := β) (by
          intro C hC
          have hne : C ≠ B := fun h => hB (h ▸ hC)
          rcases he with h | h | h
          · rw [h]
            exact (P.isOrthogonal_simpleBlockRoot_of_mem hne (P.orbitBlockRep_mem B)).symm
          · rw [h]
            exact (P.isOrthogonal_simpleBlockRoot_of_mem hne (P.orbitBlockRep_partner_mem B)).symm
          · rw [h]
            exact P.isOrthogonal_simpleBlockRoots (Ne.symm hne))
        have hβα : β = α :=
          (P.pinning.normalizerRootPerm (P.orbitBlockProduct s)).injective hfix
        rw [hβα] at he
        rcases he with h | h | h
        · exact ⟨_, Or.inl h⟩
        · exact ⟨_, Or.inl h⟩
        · exact ⟨_, Or.inr h⟩
      · exact ih hp

/-- A positive root made negative by an orbit lift is simple or the sum in an adjacent pair. -/
theorem signChange_orbitLift (a : P.pinning.base.support)
    {α : P.pinning.rootIndex} (hα : P.pinning.base.IsPos α)
    (hneg : ¬ P.pinning.base.IsPos (P.pinning.normalizerRootPerm (P.orbitLift a) α)) :
    ∃ b : P.pinning.base.support, α = b ∨ α = P.simpleBlockRoot b :=
  P.signChange_orbitBlockProduct Finset.univ hα hneg

end GaloisCompatiblePinningData
end Langlands.GroupScheme
