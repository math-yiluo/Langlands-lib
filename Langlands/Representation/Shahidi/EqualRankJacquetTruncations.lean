import Langlands.HarmonicAnalysis.PadicAdditiveConductorProof
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Shahidi.EqualRankMatrixCutoffs
import Langlands.Representation.Shahidi.LeviJacquetTruncation

/-! # Levi-normalized truncations preserved by principal right multiplication -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear
open scoped Pointwise

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "U" => upperUnipotent (n + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier
local notation "K[" j "]" => Conductor.principalLevelSubgroup F.Carrier n j

/-- Every large enough principal subgroup preserves the truncation
from the right, and the same level serves for all the required compact subsets. -/
def HasEqualRankJacquetTruncations (Γ : OpenSubgroup U) (j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∀ C : Set Mat, IsCompact C →
    ∃ L : OpenAddSubgroup Mat, IsCompact (L : Set Mat) ∧ C ⊆ (L : Set Mat) ∧
      (∀ u ∈ Γ, u • (L : Set Mat) ⊆ L) ∧
      ∀ k ∈ K[j], ∀ X : Mat, X * k.val ∈ L ↔ X ∈ L

private theorem exists_rightPrincipal_preserves (L : OpenAddSubgroup Mat)
    (hL : IsCompact (L : Set Mat)) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ k ∈ K[j], ∀ X ∈ L, X * k.val ∈ L := by
  let a (z : Mat × G) := z.1 * z.2.val
  have ha : Continuous a :=
    continuous_fst.matrix_mul (Units.continuous_val.comp continuous_snd)
  have hprod : (L : Set Mat) ×ˢ ({1} : Set G) ⊆ a ⁻¹' (L : Set Mat) := by
    rintro ⟨X, k⟩ ⟨hX, hk⟩
    have hk' : k = 1 := Set.mem_singleton_iff.mp hk
    simpa [a, hk'] using hX
  obtain ⟨D, W, _, hWo, hLD, h₁, hDW⟩ :=
    generalized_tube_lemma hL isCompact_singleton (L.isOpen.preimage ha) hprod
  obtain ⟨j₀, hj₀, hW⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset
    F.Carrier n (hWo.mem_nhds (h₁ rfl))
  refine ⟨j₀, hj₀, fun j hj k hk X hX => ?_⟩
  have hd : (X, k) ∈ D ×ˢ W := ⟨hLD hX, hW (Conductor.principalLevelSubgroup_antitone
    F.Carrier n hj hk)⟩
  exact hDW hd

set_option maxHeartbeats 2300000 in
/-- A compact Levi subgroup can be accommodated together with a small
principal subgroup. Dilating a single common lattice makes the truncations cofinal. -/
theorem exists_equalRankJacquetTruncations (Γ : OpenSubgroup U) (hΓ : IsCompact (Γ : Set U)) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ HasEqualRankJacquetTruncations F n Γ j₀ := by
  obtain ⟨L, hL, hL₀, hΓL⟩ := exists_compactOpen_radical_contains F Γ hΓ
    (jacquetMatrixLattice F r r 0 : Set Mat) (jacquetMatrixLattice_isCompact F r r 0)
  obtain ⟨j₀, hj₀, hK⟩ := exists_rightPrincipal_preserves F n L hL
  refine ⟨j₀, hj₀, fun j hj C hC => ?_⟩
  obtain ⟨d, hd⟩ := exists_le_jacquetMatrixLattice F hC
  let a := (T).uniformizer ^ d
  have ha : a ≠ 0 := by
    apply zpow_ne_zero
    apply (T).discreteValuation.ne_zero_iff.mp
    rw [(T).discreteValuation_uniformizer]
    exact WithZero.exp_ne_zero
  let e : Mat ≃ₜ Mat := Homeomorph.smulOfNeZero a ha
  let L' : OpenAddSubgroup Mat :=
    { toAddSubgroup := L.toAddSubgroup.comap
        { toFun := fun X => a • X
          map_zero' := smul_zero a
          map_add' := smul_add a }
      isOpen' := L.isOpen.preimage e.continuous }
  refine ⟨L', e.isCompact_preimage.mpr hL, fun X hX => ?_, ?_, ?_⟩
  · change a • X ∈ L
    apply hL₀
    apply (mem_jacquetMatrixLattice F).mpr
    intro i k
    change a * X i k ∈ (T).additiveLattice 0
    rw [(T).mul_mem_additiveLattice_iff ha]
    have he : (T).ord a = d := by rw [(T).ord_zpow, (T).ord_uniformizer, mul_one]
    rw [he, zero_add]
    exact (mem_jacquetMatrixLattice F).mp (hd hX) i k
  · intro u hu Y hY
    obtain ⟨X, hX, rfl⟩ := Set.mem_smul_set.mp hY
    change a • (u • X) ∈ L
    have he : a • (u • X) = u • (a • X) := by
      simp only [leviUnipotent_smul_def, Matrix.mul_smul, Matrix.smul_mul]
    rw [he]
    exact hΓL u hu (Set.mem_smul_set.mpr ⟨a • X, hX, rfl⟩)
  · have hm (k : G) (hk : k ∈ K[j]) (X : Mat) (hX : X ∈ L') : X * k.val ∈ L' := by
      change a • (X * k.val) ∈ L
      rw [← Matrix.smul_mul]
      exact hK j hj k hk _ hX
    intro k hk X
    refine ⟨fun hX => ?_, hm k hk X⟩
    have h := hm k⁻¹ ((K[j]).inv_mem hk) _ hX
    rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h

end Langlands.Shahidi
