import Langlands.Global.GeneralLinearResidualBlockSwapGeneralPoint
import Langlands.Global.AdelicCuspidalWeylIndex
import Langlands.Global.AdelicStandardWeylSteps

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

end Langlands.Global.GeneralLinearResidual
