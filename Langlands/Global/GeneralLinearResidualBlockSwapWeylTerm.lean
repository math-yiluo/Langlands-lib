import Langlands.Global.GeneralLinearResidualBlockSwapGeneralPoint
import Langlands.Global.AdelicCuspidalWeylIndex
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.GroupScheme.Rational.GeneralLinearProof

/-! # The block swap in the standard-family Weyl sum

The permutation point of the two-block swap carries the source simple Levi roots
onto the target simple Levi roots. The corresponding ordinary intertwining
operator on the spectral line is independent of the normalizer lift of this class.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Aubert.General.RationalPointFamily (schemeWeylCharacterAction
  schemeWeylCharacterAction_mk)
open Langlands.Automorphic (blockSwap)
open Langlands.Automorphic.GroupSchemeFunctions (IsLeftInvariantUnder)
open Langlands.GeneralLinear (BlockShape)
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex)

private theorem mem_uncuts_twoBlocks_rankCast_iff {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = d) (i : Fin (d - 1)) :
    i ∈ ((Shahidi.twoBlocks a b ha hb).rankCast hab).uncuts ↔ i.val + 1 ≠ a := by
  let E := (Shahidi.twoBlocks a b ha hb).rankCast hab
  let c : Fin (d - 1) := ⟨a - 1, by omega⟩
  have hcut : c ∈ E.cuts := by
    by_contra hn
    have he := (blockShapeWeight_eq_iff_blockIndex_eq E _ _).mpr
      ((blockIndex_adjacent_eq_iff E c).mpr hn)
    let x : Fin a := ⟨a - 1, by omega⟩
    let : NeZero b := ⟨by omega⟩
    have hx : (adjacentRootPair c).val.1 = E.index (0 : Fin 2) x := by
      apply Fin.ext
      change a - 1 = ((Shahidi.twoBlocks a b ha hb).index (0 : Fin 2) x).val
      rw [Shahidi.twoBlocks_index_first]
      rfl
    have hy : (adjacentRootPair c).val.2 = E.index (1 : Fin 2) (0 : Fin b) := by
      apply Fin.ext
      change a - 1 + 1 = ((Shahidi.twoBlocks a b ha hb).index (1 : Fin 2) (0 : Fin b)).val
      rw [Shahidi.twoBlocks_index_second]
      simp
      omega
    rw [hx, hy, blockShapeWeight_index, blockShapeWeight_index] at he
    exact (by decide : -(0 : ℤ) ≠ -(1 : ℤ)) he
  have hs : {c} ⊆ E.cuts := Finset.singleton_subset_iff.mpr hcut
  have hc : E.cuts = {c} := (Finset.eq_of_subset_of_card_le hs (by
    rw [E.cuts_card, Finset.card_singleton]
    change 2 - 1 ≤ 1
    decide)).symm
  change i ∈ E.uncuts ↔ _
  rw [BlockShape.mem_uncuts_iff, hc, Finset.mem_singleton, Fin.ext_iff]
  dsimp only [c]
  omega

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "τ" => blockSwap (hab_blockSwap r t)

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The lift of the block swap to the normalizer of the standard diagonal torus. -/
def blockSwapNormalizer : normalizerPoints (fam).i :=
  permNormalizer F (τ⁻¹)

omit [NumberField F] in
private theorem blockSwapNormalizer_inv_action :
    schemeWeylCharacterAction (fam).i
        ((QuotientGroup.mk (blockSwapNormalizer F r t) : relativeWeylGroup (fam).i)⁻¹) =
      permutationAction (Fin N) F τ := by
  rw [map_inv, schemeWeylCharacterAction_mk]
  change (weylAction (diagonalTorus (Fin N) 𝕜) (permNormalizer F (τ⁻¹)))⁻¹ = _
  rw [weylAction_permNormalizer, map_inv, inv_inv]

private theorem blockSwap_adjacent (i : Fin (N - 1)) (hi : i ∈ (C).uncuts) :
    ∃ j ∈ (B).uncuts, τ (adjacentRootPair i).val.1 = (adjacentRootPair j).val.1 ∧
      τ (adjacentRootPair i).val.2 = (adjacentRootPair j).val.2 := by
  have hC : C = (Shahidi.twoBlocks (t + 1) (r + 1) (Nat.succ_pos _) (Nat.succ_pos _)).rankCast
      (hba_blockSwap r t) := rfl
  rw [hC, mem_uncuts_twoBlocks_rankCast_iff] at hi
  have hp (x : Fin N) :
      (τ x).val = if x.val < t + 1 then r + 1 + x.val else x.val - (t + 1) := by
    rw [blockSwap_eq_openCellPermutation, openCellPermutation_val]
  let j : Fin (N - 1) := ⟨(τ (adjacentRootPair i).val.1).val, by
    rw [hp]
    change (if i.val < t + 1 then r + 1 + i.val else i.val - (t + 1)) < N - 1
    split_ifs <;> omega⟩
  refine ⟨j, ?_, Fin.ext rfl, Fin.ext ?_⟩
  · change j ∈ ((Shahidi.twoBlocks (r + 1) (t + 1)
      (Nat.succ_pos _) (Nat.succ_pos _)).rankCast (hab_blockSwap r t)).uncuts
    rw [mem_uncuts_twoBlocks_rankCast_iff]
    change (τ (adjacentRootPair i).val.1).val + 1 ≠ r + 1
    rw [hp]
    change (if i.val < t + 1 then r + 1 + i.val else i.val - (t + 1)) + 1 ≠ r + 1
    split_ifs <;> omega
  · change (τ (adjacentRootPair i).val.2).val = (τ (adjacentRootPair i).val.1).val + 1
    rw [hp, hp]
    change (if i.val + 1 < t + 1 then r + 1 + (i.val + 1) else i.val + 1 - (t + 1)) =
      (if i.val < t + 1 then r + 1 + i.val else i.val - (t + 1)) + 1
    split_ifs <;> omega

omit [NumberField F] in
private theorem permutationAction_simpleRootCharacter {p : Equiv.Perm (Fin N)}
    {i j : Fin (N - 1)}
    (h₁ : p (adjacentRootPair i).val.1 = (adjacentRootPair j).val.1)
    (h₂ : p (adjacentRootPair i).val.2 = (adjacentRootPair j).val.2) :
    permutationAction (Fin N) F p (simpleRootCharacter F i) = simpleRootCharacter F j := by
  apply (characterCoordEquiv (Fin N) F).injective
  funext k
  rw [characterCoordEquiv_permutationAction]
  simp only [characterCoordEquiv_simpleRootCharacter, rootCoord, Pi.sub_apply,
    Pi.single_apply, ← h₁, ← h₂]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_eq]

set_option maxHeartbeats 600000 in
omit [NumberField F] in
/-- The inverse of the block-swap class carries the target simple Levi roots onto
the source simple Levi roots. -/
theorem blockSwapNormalizer_matches :
    schemeWeylCharacterAction (fam).i
        ((QuotientGroup.mk (blockSwapNormalizer F r t) : relativeWeylGroup (fam).i)⁻¹) ''
        (J).val = (I).val := by
  rw [blockSwapNormalizer_inv_action F r t]
  change permutationAction (Fin N) F τ '' blockSimpleRoots F C = blockSimpleRoots F B
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨j, hj, h₁, h₂⟩ := blockSwap_adjacent r t i hi
    exact ⟨j, hj, (permutationAction_simpleRootCharacter F r t h₁ h₂).symm⟩
  · have hB : (B).length = 2 := rfl
    have hC : (C).length = 2 := rfl
    simpa only [blockSimpleRoots, Set.ncard_image_of_injective _
      (permutationAction (Fin N) F τ).injective, Set.ncard_image_of_injective _
      (simpleRootCharacter_injective F), Set.ncard_coe_finset, BlockShape.uncuts_card, hB, hC]
      using (le_rfl : N - 2 ≤ N - 2)
  · exact ((B).uncuts.finite_toSet.image (simpleRootCharacter F))

/-- The Weyl class of the canonical swap is a summation index for the
standard-family Gram formula. -/
def blockSwapMatchingWeylIndex : (fam).LeviMatchingWeylIndex I J :=
  ⟨QuotientGroup.mk (blockSwapNormalizer F r t), blockSwapNormalizer_matches F r t⟩

set_option maxHeartbeats 1500000 in
/-- Every standard-family presentation of the block-swap Weyl class gives the same
intertwining operator on the two-block line for an invariant source section. -/
theorem blockSwapIntertwiningOperatorOnLine_eq_family_of_class
    (n : normalizerPoints (fam).i)
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = (blockSwapMatchingWeylIndex F r t).val)
    (c : (fam).M J ⟶ (fam).M I) (ret : (fam).P J ⟶ (fam).M J)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) n.val c)
    (hret : (fam).l J ≫ ret = 𝟙 ((fam).M J))
    (φ : AdelicGL F N → ℂ)
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I))
      (blockSwapSchemeSection F r t φ)) (z : ℂ) :
    (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
      (isIwasawaCompact_p_blockIndex F N C) ((fam).iU I) ((fam).l I) ((fam).iU J)
      c ret n.val (blockSwapSchemeSection F r t φ) (z • blockSwapLineFamilyParameter F r t) =
    blockSwapIntertwiningOperatorOnLine F r t φ z := by
  let n₀ := blockSwapNormalizer F r t
  change (QuotientGroup.mk n : relativeWeylGroup (fam).i) = QuotientGroup.mk n₀ at hn
  have hcent : (n₀⁻¹ * n).val ∈ centralizerPoints (fam).i :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hn.symm)
  have hlevi : (n₀⁻¹ * n).val ∈ standardLeviPoints (fam).i (fam).ν (I).val :=
    centralizerPoints_le_standardLeviPoints (fam).i (fam).ν (I).val hcent
  obtain ⟨m, hm⟩ := ((fam).mem_standardLeviPoints_iff I _).mp hlevi
  have hn_eq : n.val = n₀.val * (m ≫ ((fam).l I ≫ (fam).p I).hom.hom) := by
    rw [hm, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  obtain ⟨c₀, ret₀, hw₀, hret₀, hop⟩ :=
    exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  funext g
  rw [← hop φ z]
  exact ((fam).intertwiningOperator_eq_of_eq_mul_levi (isIwasawaCompact_p F N)
    rfl hw₀ hw hret₀ hret m hn_eq (blockSwapSchemeSection F r t φ) hφ
    (z • blockSwapLineFamilyParameter F r t) g).symm

section Classification

omit [NumberField F] in
private theorem adjacentRootPair_eq_of_permutationAction {p : Equiv.Perm (Fin N)} {i j : Fin (N - 1)}
    (h : permutationAction (Fin N) F p (simpleRootCharacter F i) = simpleRootCharacter F j) :
    p (adjacentRootPair i).val.1 = (adjacentRootPair j).val.1 ∧
      p (adjacentRootPair i).val.2 = (adjacentRootPair j).val.2 := by
  let e : {u : Fin N × Fin N // u.1 ≠ u.2} :=
    ⟨(p (adjacentRootPair i).val.1, p (adjacentRootPair i).val.2),
      fun h => (adjacentRootPair i).property (p.injective h)⟩
  have he : characterCoordEquiv (Fin N) F
      (permutationAction (Fin N) F p (simpleRootCharacter F i)) = rootCoord e.val := by
    funext k
    rw [characterCoordEquiv_permutationAction]
    simp only [characterCoordEquiv_simpleRootCharacter, rootCoord, Pi.sub_apply,
      Pi.single_apply, e, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [h, characterCoordEquiv_simpleRootCharacter] at he
  have heq : adjacentRootPair j = e := rootCoord_injective he
  exact ⟨(congrArg (fun u => u.val.1) heq).symm, (congrArg (fun u => u.val.2) heq).symm⟩

private theorem blockSwap_or_one_of_adjacent (p : Equiv.Perm (Fin N))
    (h : ∀ (i : ℕ) (hi : i + 1 < N), i ≠ t →
      (p ⟨i + 1, hi⟩).val = (p ⟨i, by omega⟩).val + 1 ∧
        (p ⟨i, by omega⟩).val ≠ r) :
    p = τ ∨ (r = t ∧ p = 1) := by
  let u := (p ⟨0, by omega⟩).val
  let v := (p ⟨t + 1, by omega⟩).val
  have hFirst (i : ℕ) (hi : i < t + 1) : (p ⟨i, by omega⟩).val = u + i := by
    induction i with
    | zero => exact (Nat.add_zero u).symm
    | succ i ih =>
      have hstep := (h i (by omega) (by omega)).1
      exact hstep.trans (congrArg (· + 1) (ih (by omega)))
  have hSecond (j : ℕ) (hj : j < r + 1) : (p ⟨t + 1 + j, by omega⟩).val = v + j := by
    induction j with
    | zero => exact (Nat.add_zero v).symm
    | succ j ih =>
      have hstep := (h (t + 1 + j) (by omega) (by omega)).1
      exact hstep.trans (congrArg (· + 1) (ih (by omega)))
  have hSecondAt (i : Fin N) (hi : t + 1 ≤ i.val) : (p i).val = v + (i.val - (t + 1)) := by
    let j := i.val - (t + 1)
    have hj : j < r + 1 := by dsimp [j]; omega
    have he : i = ⟨t + 1 + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    exact (congrArg (fun x => (p x).val) he).trans (hSecond j hj)
  have hStart : u = 0 ∨ v = 0 := by
    obtain ⟨i, hi⟩ := p.surjective (0 : Fin N)
    have h0 : (p i).val = 0 := by simpa only [Fin.val_zero] using congrArg Fin.val hi
    by_cases hcut : i.val < t + 1
    · have hEq := hFirst i.val hcut
      change (p i).val = u + i.val at hEq
      exact Or.inl (by omega)
    · have hEq := hSecondAt i (by omega)
      exact Or.inr (by omega)
  rcases hStart with hu | hv
  · have hvt : t < v := by
      by_contra hn
      have hv' := hFirst v (by omega)
      rw [hu, zero_add] at hv'
      have he : p ⟨v, by omega⟩ = p ⟨t + 1, by omega⟩ := Fin.ext hv'
      have hve := congrArg Fin.val (p.injective he)
      change v = t + 1 at hve
      omega
    have hvBound := (p ⟨t + 1 + r, by omega⟩).isLt
    rw [hSecond r (by omega)] at hvBound
    have hv : v = t + 1 := by omega
    have hid : p = 1 := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      change (p i).val = i.val
      by_cases hi : i.val < t + 1
      · exact (hFirst i.val hi).trans (by rw [hu, zero_add])
      · have hh := hSecondAt i (by omega)
        rw [hv] at hh
        omega
    right
    refine ⟨?_, hid⟩
    by_contra hne
    have hcut := (h r (by omega) hne).2
    let i : Fin N := ⟨r, by omega⟩
    exact hcut (congrArg (fun q : Equiv.Perm (Fin N) => (q i).val) hid)
  · have hur : r < u := by
      by_contra hn
      have hu' := hSecond u (by omega)
      rw [hv, zero_add] at hu'
      have he : p ⟨t + 1 + u, by omega⟩ = p ⟨0, by omega⟩ := Fin.ext hu'
      have he' := congrArg Fin.val (p.injective he)
      change t + 1 + u = 0 at he'
      omega
    have huBound := (p ⟨t, by omega⟩).isLt
    rw [hFirst t (by omega)] at huBound
    have hu : u = r + 1 := by omega
    left
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [blockSwap_eq_openCellPermutation, openCellPermutation_val]
    split_ifs with hi
    · exact (hFirst i.val hi).trans (by rw [hu])
    · exact (hSecondAt i (by omega)).trans (by rw [hv, zero_add])

omit [NumberField F] in
private theorem blockFamilyCharacterAction_injective :
    Function.Injective (schemeWeylCharacterAction (fam).i) := by
  apply (injective_iff_map_eq_one _).mpr
  intro q hq
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  rw [schemeWeylCharacterAction_mk] at hq
  exact (QuotientGroup.eq_one_iff n).mpr (Subgroup.mem_subgroupOf.mpr
    (mem_centralizerPoints_of_weylAction_eq_one F hq))

omit [NumberField F] in
theorem blockSwapTargetShape_eq_source_of_eq (hrt : r = t) : C = B := by
  subst t
  rfl

/-- The identity Weyl class is a matching index when the block sizes coincide. -/
def blockSwapIdentityMatchingWeylIndex (hrt : r = t) : (fam).LeviMatchingWeylIndex I J :=
  ⟨1, by
    change (schemeWeylCharacterAction (fam).i 1⁻¹) '' blockSimpleRoots F C =
      blockSimpleRoots F B
    rw [inv_one, map_one, blockSwapTargetShape_eq_source_of_eq r t hrt]
    exact Set.image_id _⟩

omit [NumberField F] in
set_option maxHeartbeats 1500000 in
/-- The swap is the only matching Weyl class if the block sizes differ.
For equal sizes the other possible matching class is the identity. -/
theorem blockSwapMatchingWeylIndex_eq_or_one (j : (fam).LeviMatchingWeylIndex I J) :
    j = blockSwapMatchingWeylIndex F r t ∨ (r = t ∧ j.val = 1) := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (j.val⁻¹)
  obtain ⟨p, hp⟩ := exists_permutationAction_eq_weylAction F n
  have hAct : schemeWeylCharacterAction (fam).i j.val⁻¹ = permutationAction (Fin N) F p := by
    rw [← hn, schemeWeylCharacterAction_mk]
    exact hp.symm
  have hRoots := j.property
  rw [hAct] at hRoots
  change permutationAction (Fin N) F p '' blockSimpleRoots F C = blockSimpleRoots F B at hRoots
  have hC : C = (Shahidi.twoBlocks (t + 1) (r + 1) (Nat.succ_pos _) (Nat.succ_pos _)).rankCast
      (hba_blockSwap r t) := rfl
  have hStep (i : ℕ) (hi : i + 1 < N) (hit : i ≠ t) :
      (p ⟨i + 1, hi⟩).val = (p ⟨i, by omega⟩).val + 1 ∧ (p ⟨i, by omega⟩).val ≠ r := by
    let a : Fin (N - 1) := ⟨i, by omega⟩
    have ha : a ∈ (C).uncuts := by
      rw [hC, mem_uncuts_twoBlocks_rankCast_iff]
      change i + 1 ≠ t + 1
      omega
    have hh : permutationAction (Fin N) F p (simpleRootCharacter F a) ∈ blockSimpleRoots F B :=
      hRoots ▸ ⟨simpleRootCharacter F a, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, hb, hab⟩ := hh
    obtain ⟨h₁, h₂⟩ := adjacentRootPair_eq_of_permutationAction F r t hab.symm
    have h₁' : (p ⟨i, by omega⟩).val = b.val := congrArg Fin.val h₁
    have h₂' : (p ⟨i + 1, hi⟩).val = b.val + 1 := congrArg Fin.val h₂
    change b ∈ ((Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos _) (Nat.succ_pos _)).rankCast
      (hab_blockSwap r t)).uncuts at hb
    rw [mem_uncuts_twoBlocks_rankCast_iff] at hb
    exact ⟨h₂'.trans (congrArg (· + 1) h₁'.symm), fun he => hb (by omega)⟩
  rcases blockSwap_or_one_of_adjacent r t p hStep with hswap | ⟨hrt, hone⟩
  · left
    apply Subtype.ext
    apply inv_injective
    apply blockFamilyCharacterAction_injective F r t
    rw [hAct, hswap]
    exact (blockSwapNormalizer_inv_action F r t).symm
  · right
    refine ⟨hrt, ?_⟩
    apply inv_injective
    apply blockFamilyCharacterAction_injective F r t
    rw [hAct, hone, map_one, inv_one, map_one]

end Classification

end Langlands.Global.GeneralLinearResidual
