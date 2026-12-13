import Langlands.LocalField.NonzeroParameter
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Shahidi.EqualRankMatrixCutoffs
import Langlands.Representation.Shahidi.LeviJacquetTruncation
import Langlands.Representation.Shahidi.RectangularExchangeColumnCoordinates

/-! # Product truncations for the adjacent-rank exchange -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear
open scoped Pointwise

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "r" => m + 1
local notation "b" => 1 + (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "BMat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (1 + (m + 1))) F.Carrier
local notation "U" => upperUnipotent (m + 1) F.Carrier × upperUnipotent (1 + (m + 1)) F.Carrier
local notation "K[" j "]" => Conductor.principalLevelSubgroup F.Carrier m j
local notation "head" => (exchangeColumnHead : Mat →+ XMat)
local notation "tail" => (exchangeColumnTail : Mat →+ BMat)
local notation "inc" => (exchangeColumnIncludeTail : BMat →+ Mat)

private def dilateLattice {i j : ℕ}
    (L : OpenAddSubgroup (Matrix (Fin i) (Fin j) F.Carrier)) (a : F.Carrier) :
    OpenAddSubgroup (Matrix (Fin i) (Fin j) F.Carrier) where
  toAddSubgroup := L.toAddSubgroup.comap
    { toFun := fun Y => a • Y
      map_zero' := smul_zero a
      map_add' := smul_add a }
  isOpen' := L.isOpen.preimage (continuous_const.smul continuous_id)

private theorem exists_dilateLattice {i j : ℕ}
    (L : OpenAddSubgroup (Matrix (Fin i) (Fin j) F.Carrier))
    (hL : IsCompact (L : Set (Matrix (Fin i) (Fin j) F.Carrier)))
    (C : Set (Matrix (Fin i) (Fin j) F.Carrier)) (hC : IsCompact C) :
    ∃ a : F.Carrier, a ≠ 0 ∧
      IsCompact (dilateLattice F L a : Set (Matrix (Fin i) (Fin j) F.Carrier)) ∧
      C ⊆ dilateLattice F L a := by
  let act (z : Matrix (Fin i) (Fin j) F.Carrier × F.Carrier) := z.2 • z.1
  have hact : Continuous act := continuous_snd.smul continuous_fst
  have hprod : C ×ˢ ({0} : Set F.Carrier) ⊆ act ⁻¹' (L : Set _) := by
    rintro ⟨Y, a⟩ ⟨_, ha⟩
    have he : a = 0 := Set.mem_singleton_iff.mp ha
    simp [act, he]
  obtain ⟨D, W, _, hWo, hCD, h₀, hDW⟩ :=
    generalized_tube_lemma hC isCompact_singleton (L.isOpen.preimage hact) hprod
  obtain ⟨a, ha, haW⟩ := Langlands.LocalField.exists_nonzero_mem_of_mem_nhds_zero
    F.Carrier (hWo.mem_nhds (h₀ rfl))
  refine ⟨a, ha, (Homeomorph.smulOfNeZero a ha).isCompact_preimage.mpr hL, ?_⟩
  exact fun Y hY => hDW (show (Y, a) ∈ D ×ˢ W from ⟨hCD hY, haW⟩)

private theorem exists_leftPrincipal_preserves (L : OpenAddSubgroup Mat)
    (hL : IsCompact (L : Set Mat)) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ k ∈ K[j], ∀ Y ∈ L, k.val * Y ∈ L := by
  let act (z : Mat × G) := z.2.val * z.1
  have hact : Continuous act := (Units.continuous_val.comp continuous_snd).matrix_mul continuous_fst
  have hprod : (L : Set Mat) ×ˢ ({1} : Set G) ⊆ act ⁻¹' (L : Set Mat) := by
    rintro ⟨Y, k⟩ ⟨hY, hk⟩
    have he : k = 1 := Set.mem_singleton_iff.mp hk
    simpa [act, he] using hY
  obtain ⟨D, W, _, hWo, hLD, h₁, hDW⟩ :=
    generalized_tube_lemma hL isCompact_singleton (L.isOpen.preimage hact) hprod
  obtain ⟨j₀, hj₀, hW⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset
    F.Carrier m (hWo.mem_nhds (h₁ rfl))
  refine ⟨j₀, hj₀, fun j hj k hk Y hY => ?_⟩
  exact hDW (show (Y, k) ∈ D ×ˢ W from
    ⟨hLD hY, hW (Conductor.principalLevelSubgroup_antitone F.Carrier m hj hk)⟩)

/-- The open additive subgroup with separate first-column and square cutoffs. -/
def adjacentExchangeColumnProduct (A : OpenAddSubgroup XMat) (B : OpenAddSubgroup BMat) :
    OpenAddSubgroup Mat where
  toAddSubgroup := (A.toAddSubgroup.prod B.toAddSubgroup).comap ((head).prod tail)
  isOpen' := (A.isOpen.prod B.isOpen).preimage
    (continuous_exchangeColumnHead.prodMk continuous_exchangeColumnTail)

/-- The first-column lattice may be chosen before the required square cutoff.
The product truncations contain the requested thresholds and are stable under
both the given Levi subgroup and a fixed small principal subgroup. -/
def HasAdjacentExchangeTruncations (Γ : OpenSubgroup U) (j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∀ C : Set Mat, IsCompact C → ∀ H : Set XMat, IsCompact H →
    ∃ A : OpenAddSubgroup XMat, IsCompact (A : Set XMat) ∧ H ⊆ (A : Set XMat) ∧
      ∀ D : Set BMat, IsCompact D →
        ∃ B : OpenAddSubgroup BMat, IsCompact (B : Set BMat) ∧ D ⊆ (B : Set BMat) ∧
          C ⊆ (adjacentExchangeColumnProduct F m A B : Set Mat) ∧
          (∀ u ∈ Γ, u • (adjacentExchangeColumnProduct F m A B : Set Mat) ⊆ adjacentExchangeColumnProduct F m A B) ∧
          ∀ k ∈ K[j], ∀ Y : Mat,
            k.val * Y ∈ adjacentExchangeColumnProduct F m A B ↔ Y ∈ adjacentExchangeColumnProduct F m A B

@[simp] theorem mem_adjacentExchangeColumnProduct (A : OpenAddSubgroup XMat)
    (B : OpenAddSubgroup BMat) (Y : Mat) :
    Y ∈ adjacentExchangeColumnProduct F m A B ↔ head Y ∈ A ∧ tail Y ∈ B := Iff.rfl

/-- The product truncation is compact when its two factors are compact. -/
theorem isCompact_adjacentExchangeColumnProduct (A : OpenAddSubgroup XMat)
    (B : OpenAddSubgroup BMat) (hA : IsCompact (A : Set XMat)) (hB : IsCompact (B : Set BMat)) :
    IsCompact (adjacentExchangeColumnProduct F m A B : Set Mat) :=
  exchangeJoinColumnsHomeomorph.symm.isCompact_preimage.mpr (hA.prod hB)

set_option maxHeartbeats 2400000 in
/-- Common product truncations exist at adjacent ranks. -/
theorem exists_adjacentExchangeTruncations (Γ : OpenSubgroup U) (hΓ : IsCompact (Γ : Set U)) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ HasAdjacentExchangeTruncations F m Γ j₀ := by
  obtain ⟨L₀, hL₀, _, hΓL₀⟩ := exists_compactOpen_radical_contains F Γ hΓ ∅ isCompact_empty
  obtain ⟨j₀, hj₀, hK₀⟩ := exists_leftPrincipal_preserves F m L₀ hL₀
  refine ⟨j₀, hj₀, fun j hj C hC H hH => ?_⟩
  let lift (X : XMat) : Mat := exchangeJoinColumns X (0 : BMat)
  have hlift : Continuous lift := continuous_joinExchangeColumns.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, _, hL, hCL⟩ := exists_dilateLattice F L₀ hL₀ _ (hC.union (hH.image hlift))
  let L := dilateLattice F L₀ a
  let A : OpenAddSubgroup XMat :=
    { toAddSubgroup := L.toAddSubgroup.map head
      isOpen' := isOpenMap_exchangeColumnHead _ L.isOpen }
  have hA : IsCompact (A : Set XMat) := hL.image continuous_exchangeColumnHead
  refine ⟨A, hA, ?_, fun D hD => ?_⟩
  · intro X hX
    exact ⟨lift X, hCL (Set.mem_union_right _ (Set.mem_image_of_mem _ hX)),
      exchangeColumnHead_join X 0⟩
  let B₀ : OpenAddSubgroup BMat :=
    { toAddSubgroup := L.toAddSubgroup.comap inc
      isOpen' := L.isOpen.preimage continuous_exchangeColumnIncludeTail }
  have hB₀ : IsCompact (B₀ : Set BMat) := by
    have he : (B₀ : Set BMat) = tail '' ((L : Set Mat) ∩ head ⁻¹' ({0} : Set XMat)) := by
      ext Z
      constructor
      · intro hZ
        exact ⟨inc Z, ⟨hZ, Set.mem_singleton_iff.mpr (exchangeColumnHead_includeTail Z)⟩,
          exchangeColumnTail_includeTail Z⟩
      · rintro ⟨Y, ⟨hY, hhead⟩, rfl⟩
        change inc (tail Y) ∈ L
        rwa [exchangeColumnIncludeTail_tail_of_head_eq_zero Y (Set.mem_singleton_iff.mp hhead)]
    rw [he]
    exact (hL.inter_right (isClosed_singleton.preimage continuous_exchangeColumnHead)).image
      continuous_exchangeColumnTail
  obtain ⟨a', _, hB, hDB⟩ := exists_dilateLattice F B₀ hB₀ _
    (hD.union (hL.image continuous_exchangeColumnTail))
  let B := dilateLattice F B₀ a'
  have htailL {Y : Mat} (hY : Y ∈ L) : tail Y ∈ B :=
    hDB (Set.mem_union_right _ (Set.mem_image_of_mem _ hY))
  let P := adjacentExchangeColumnProduct F m A B
  have hLP {Y : Mat} (hY : Y ∈ L) : Y ∈ P := ⟨⟨Y, hY, rfl⟩, htailL hY⟩
  have preserve (S : Mat → Mat) (hadd : ∀ Y Z, S (Y + Z) = S Y + S Z)
      (hsmul : ∀ (t : F.Carrier) Y, S (t • Y) = t • S Y)
      (hSL₀ : ∀ Y ∈ L₀, S Y ∈ L₀) (hker : ∀ Y, head Y = 0 → head (S Y) = 0) :
      ∀ Y ∈ P, S Y ∈ P := by
    have hSL {Y : Mat} (hY : Y ∈ L) : S Y ∈ L := by
      change a • S Y ∈ L₀
      rw [← hsmul]
      exact hSL₀ _ hY
    intro Y hY
    obtain ⟨hhead, htail⟩ := (mem_adjacentExchangeColumnProduct F m A B Y).mp hY
    obtain ⟨Z, hZ, hZY⟩ := hhead
    let W := Y - Z
    have hW₀ : head W = 0 := by simp [W, hZY]
    have hWB : tail W ∈ B := by
      rw [show tail W = tail Y - tail Z from map_sub tail Y Z]
      exact B.sub_mem htail (htailL hZ)
    have haW : a' • W ∈ L := by
      change inc (a' • tail W) ∈ L at hWB
      rwa [exchangeColumnIncludeTail_smul, exchangeColumnIncludeTail_tail_of_head_eq_zero W hW₀] at hWB
    have hSWB : tail (S W) ∈ B := by
      have he := hSL haW
      rw [hsmul] at he
      change inc (a' • tail (S W)) ∈ L
      rwa [exchangeColumnIncludeTail_smul,
        exchangeColumnIncludeTail_tail_of_head_eq_zero (S W) (hker W hW₀)]
    have hSW : S W ∈ P := by
      refine ⟨?_, hSWB⟩
      change head (S W) ∈ A
      rw [hker W hW₀]
      exact A.zero_mem
    have he : Z + W = Y := by simp [W, add_comm Z (Y - Z)]
    rw [← he, hadd]
    exact P.add_mem (hLP (hSL hZ)) hSW
  refine ⟨B, hB, fun Y hY => hDB (Set.mem_union_left _ hY),
    fun Y hY => hLP (hCL (Set.mem_union_left _ hY)), ?_, ?_⟩
  · intro u hu Y hY
    obtain ⟨Z, hZ, rfl⟩ := Set.mem_smul_set.mp hY
    refine preserve (fun W => u • W) ?_ ?_ (fun W hW => ?_) ?_ Z hZ
    · intro V W
      simp only [leviUnipotent_smul_def, Matrix.mul_add, Matrix.add_mul]
    · intro t W
      simp only [leviUnipotent_smul_def, Matrix.mul_smul, Matrix.smul_mul]
    · exact hΓL₀ u hu (Set.mem_smul_set.mpr ⟨W, hW, rfl⟩)
    · intro W hW
      rw [leviUnipotent_smul_def, exchangeColumnHead_mul_upperUnipotent,
        exchangeColumnHead_mulLeft, hW, Matrix.mul_zero]
  · have hleft (k : G) (hk : k ∈ K[j]) (Y : Mat) (hY : Y ∈ P) : k.val * Y ∈ P := by
      refine preserve (fun W => k.val * W) (Matrix.mul_add _) (fun t W => Matrix.mul_smul _ _ _)
        (hK₀ j hj k hk) ?_ Y hY
      intro W hW
      rw [exchangeColumnHead_mulLeft, hW, Matrix.mul_zero]
    intro k hk Y
    refine ⟨fun hY => ?_, hleft k hk Y⟩
    have he := hleft k⁻¹ ((K[j]).inv_mem hk) _ hY
    rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at he

end Langlands.Shahidi
