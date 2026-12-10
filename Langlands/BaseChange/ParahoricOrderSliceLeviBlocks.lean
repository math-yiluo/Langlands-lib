import Langlands.BaseChange.CompactSlopeDeterminantCutoff
import Langlands.BaseChange.ParahoricOrderSlice
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation

/-! # The individual Levi block orders in a parahoric order slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet ChainCosetCompression DiagonalChainCoset GeneralLinear
  Geometric RotationCosetLeviBlocks RotationCosetTables ValuativeRel
open Classical

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (B C : BlockShape (m + 1))

/-- The order on one Levi block is the level shape of the restricted jumps. -/
abbrev parahoricOrderSliceBlockShape (w : MinimalRepresentatives B C) (i : Fin B.length) :
    BlockShape (B.size i) := levelShape (restrictedJumps B C w.val i)

/-- At shift zero the restricted chain subgroup is the parahoric of the block order. -/
theorem parahoricOrderSliceBlockSubgroup {π : 𝒪[F]} (hπ : Irreducible π)
    (w : MinimalRepresentatives B C) (i : Fin B.length) :
    chainSubgroup hπ C.length (restrictedJumps B C w.val i) =
      J0 F (blkOf (parahoricOrderSliceBlockShape B C w i)) := by
  obtain ⟨hanti, hbd⟩ := antitone_restrictedJumps w.property i
  exact (chainCoset_eq_rotationCoset hπ hanti (T := C.length) (e := 1) (τ := C.length)
    (Nat.one_mul _).symm (fun b => (hbd b).1) (fun b => (hbd b).2)
    (jumpCount_add_period (restrictedJumps B C w.val i) C.length) (B.positive i)).1

private theorem blkOf_levelShape_lt_iff {n : ℕ} {g : Fin n → ℤ} (hg : Antitone g) (p q : Fin n) :
    blkOf (levelShape g) q < blkOf (levelShape g) p ↔ g p < g q := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    rw [← compositionJump_lt_iff (levelShape g) p q]
    simpa only [Nat.cast_lt, Fin.val_fin_lt] using compositionJump_levelShape_lt_iff hg p q

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem inOrd_conjugate_levi_iff (w : MinimalRepresentatives B C) (ℓ : B.Levi F) :
    InOrd (blkOf C) (permutation (m + 1) F w.val * B.leviEmbedding F ℓ *
      (permutation (m + 1) F w.val)⁻¹).val ↔
      ∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B C w i)) (ℓ i).val := by
  have hlt (i : Fin B.length) (p q : Fin (B.size i)) :
      blkOf (parahoricOrderSliceBlockShape B C w i) q < blkOf (parahoricOrderSliceBlockShape B C w i) p ↔
        blkOf C (w.val (B.index i q)) < blkOf C (w.val (B.index i p)) :=
    (blkOf_levelShape_lt_iff (antitone_restrictedJumps w.property i).1 p q).trans
      (compositionJump_lt_iff C _ _)
  have he (p q : Fin (m + 1)) :
      (permutation (m + 1) F w.val * B.leviEmbedding F ℓ *
        (permutation (m + 1) F w.val)⁻¹).val (w.val p) (w.val q) =
      (B.leviEmbedding F ℓ).val p q := by
    rw [permutation_conjugate_entry]
    change (B.leviEmbedding F ℓ).val (w.val.symm (w.val p)) (w.val.symm (w.val q)) =
      (B.leviEmbedding F ℓ).val p q
    rw [w.val.symm_apply_apply, w.val.symm_apply_apply]
  constructor
  · intro h i p q
    have hp := h (w.val (B.index i p)) (w.val (B.index i q))
    rw [he, B.leviEmbedding_apply_same F ℓ i p q, ← hlt i p q] at hp
    exact hp
  · intro h p q
    obtain ⟨p', rfl⟩ := w.val.surjective p
    obtain ⟨q', rfl⟩ := w.val.surjective q
    rw [he]
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p'
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective q'
    change valuation F ((B.leviEmbedding F ℓ).val (B.index i a) (B.index j b)) ≤ 1 ∧
      (blkOf C (w.val (B.index j b)) < blkOf C (w.val (B.index i a)) →
        valuation F ((B.leviEmbedding F ℓ).val (B.index i a) (B.index j b)) < 1)
    by_cases hij : i = j
    · subst j
      rw [B.leviEmbedding_apply_same F ℓ i a b, ← hlt i a b]
      exact h i a b
    · rw [B.leviEmbedding_apply_ne F ℓ a b hij, map_zero]
      exact ⟨zero_le_one, fun _ => zero_lt_one⟩

local notation "T" => LocalFieldData.ofInstances F

private theorem valuation_eq_iff_order_eq (x y : Fˣ) :
    valuation F (x : F) = valuation F (y : F) ↔ (T).ord (x : F) = (T).ord (y : F) := by
  have hval : valuation F ((x / y : Fˣ) : F) = 1 ↔
      valuation F (x : F) = valuation F (y : F) := by
    rw [Units.val_div_eq_div_val, map_div₀,
      div_eq_one_iff_eq ((valuation F).ne_zero_iff.mpr y.ne_zero)]
  have hord : (T).ord ((x / y : Fˣ) : F) = 0 ↔ (T).ord (x : F) = (T).ord (y : F) := by
    rw [div_eq_mul_inv, Units.val_mul, (T).ord_mul x.ne_zero (y⁻¹).ne_zero,
      Units.val_inv_eq_inv_val, (T).ord_inv, add_neg_eq_zero]
  exact hval.symm.trans ((ord_eq_zero_iff_valuation_eq_one (x / y)).symm.trans hord)

/-- The conjugated order slice retains the restricted order on each block
and prescribes the sum of the block determinant orders. -/
def ParahoricOrderSliceLeviBlocksStatement : Prop :=
  ∀ (w : MinimalRepresentatives B C) (a : Fˣ) (ℓ : B.Levi F),
    permutation (m + 1) F w.val * B.leviEmbedding F ℓ * (permutation (m + 1) F w.val)⁻¹ ∈
        parahoricOrderSlice C a ↔
      (∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B C w i)) (ℓ i).val) ∧
        ∑ i, (T).ord (determinant (ℓ i) : F) = (T).ord (a : F)

theorem parahoricOrderSliceLeviBlocks : ParahoricOrderSliceLeviBlocksStatement (F := F) B C := by
  intro w a ℓ
  let r := permutation (m + 1) F w.val
  change (InOrd (blkOf C) (r * B.leviEmbedding F ℓ * r⁻¹).val ∧
    valuation F (determinant (r * B.leviEmbedding F ℓ * r⁻¹) : F) = valuation F (a : F)) ↔ _
  have hdet : determinant (r * B.leviEmbedding F ℓ * r⁻¹) = ∏ i, determinant (ℓ i) := by
    rw [map_mul, map_mul, map_inv, mul_comm (determinant r), mul_assoc, mul_inv_cancel, mul_one,
      Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding]
  rw [inOrd_conjugate_levi_iff B C, valuation_eq_iff_order_eq, hdet]
  have hord (s : Finset (Fin B.length)) :
      (T).ord ((∏ i ∈ s, determinant (ℓ i) : Fˣ) : F) = ∑ i ∈ s, (T).ord (determinant (ℓ i) : F) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Units.val_one, (T).ord_one, Finset.sum_empty]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Units.val_mul,
        (T).ord_mul (determinant (ℓ i)).ne_zero (Units.ne_zero _), ih]
  rw [hord]

end Langlands.BaseChange
