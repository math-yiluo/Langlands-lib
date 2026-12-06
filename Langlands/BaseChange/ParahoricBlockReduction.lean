import Langlands.BaseChange.RepeatedBlockShape
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardType

/-! # Reduction of the parahoric subgroup of `(s)^e` to its diagonal blocks

For `m + 1 = e s`, let `(s)^e` be the block shape with `e` blocks of size `s`. Reduction
modulo the maximal ideal followed by extraction of the diagonal blocks is a surjective
homomorphism from the parahoric subgroup `I_{(s)^e}` onto `GL_s(k)^e`. For every block shape
`α` of `s`, the parahoric subgroup `I_{α^e}` is the preimage of `P_α(k)^e`, and conjugation by
`ζ^s` rotates the blocks cyclically. -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

/-- The block shape of `s` with a single block. -/
def wholeShape (s : ℕ) (hs : 0 < s) : BlockShape s where
  length := 1
  size _ := s
  positive _ := hs
  sum_eq := by simp

variable {m s e : ℕ}

/-- The block shape `(s)^e` of `m + 1 = e s`: `e` consecutive blocks of size `s`. -/
abbrev blockRepeat (hs : 0 < s) (hN : e * s = m + 1) : BlockShape (m + 1) :=
  repeatShape (wholeShape s hs) e (m + 1) hN

/-- The coordinate in position `a` of block `j` of `(s)^e`, namely `j s + a`. -/
def blockCoord (hN : e * s = m + 1) (j : Fin e) (a : Fin s) : Fin (m + 1) :=
  ⟨j * s + a, hN ▸ RepeatedBlockShape.lt_mul_of_lt j.isLt a.isLt⟩

@[simp] theorem coe_blockCoord (hN : e * s = m + 1) (j : Fin e) (a : Fin s) :
    (blockCoord hN j a : ℕ) = j * s + a := rfl

theorem blockIndex_blockRepeat (hs : 0 < s) (hN : e * s = m + 1) (k : Fin (m + 1)) :
    (blockIndex (blockRepeat hs hN) k : ℕ) = (k : ℕ) / s := by
  rw [blockIndex_repeatShape _ e (m + 1) hN hs]
  have h0 : (blockIndex (wholeShape s hs) ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩ : ℕ) = 0 := by
    have := (blockIndex (wholeShape s hs) ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩).isLt
    change _ < 1 at this
    omega
  rw [h0]
  change (k : ℕ) / s * 1 + 0 = _
  omega

variable {F : Type u} [Field F] [ValuativeRel F]
variable (hs : 0 < s) (hN : e * s = m + 1)

/-- Block `j` of `(s)^e`, as an index of its blocks. -/
def blockRepeatIndex (j : Fin e) : Fin (blockRepeat hs hN).length :=
  ⟨j, by change (j : ℕ) < e * 1; omega⟩

/-- The diagonal-block reduction `I_{(s)^e} → GL_s(k)^e`: reduce modulo the maximal ideal and
take the `e` diagonal blocks of size `s`. -/
def blockLeviReduction : J0 F (blkOf (blockRepeat hs hN)) →* (Fin e → GeneralLinear s 𝓀[F]) where
  toFun g j := (blockRepeat hs hN).leviProjection 𝓀[F] (redJ0 _ g) (blockRepeatIndex hs hN j)
  map_one' := by
    funext j
    rw [map_one, map_one]
    rfl
  map_mul' g h := by
    funext j
    rw [map_mul, map_mul]
    rfl

theorem index_blockRepeat (j : Fin e) (a : Fin s) :
    (blockRepeat hs hN).index (blockRepeatIndex hs hN j) a = blockCoord hN j a := by
  apply Fin.ext
  have h1 := BlockShape.indexEquiv_val (blockRepeat hs hN) (blockRepeatIndex hs hN j) a
  have h := startN_repeatShape_mul (wholeShape s hs) e (m + 1) hN (q := j) j.isLt.le
  change (blockRepeat hs hN).startN (j * 1) = j * s at h
  rw [Nat.mul_one] at h
  rw [show ((blockRepeatIndex hs hN j : ℕ)) = j from rfl, h] at h1
  exact h1

theorem blockLeviReduction_apply (g : J0 F (blkOf (blockRepeat hs hN))) (j : Fin e)
    (a b : Fin s) :
    (blockLeviReduction hs hN g j : Matrix (Fin s) (Fin s) 𝓀[F]) a b =
      resF ((g : GL (Fin (m + 1)) F) (blockCoord hN j a) (blockCoord hN j b)) := by
  change ((redJ0 (blockRepeat hs hN) g : GeneralLinear (m + 1) 𝓀[F]) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F])
    ((blockRepeat hs hN).index (blockRepeatIndex hs hN j) a)
    ((blockRepeat hs hN).index (blockRepeatIndex hs hN j) b) = _
  rw [index_blockRepeat, index_blockRepeat, coe_redJ0, red_apply_resF]

theorem blockLeviReduction_surjective :
    Function.Surjective (blockLeviReduction (F := F) hs hN) := by
  intro q
  let ℓ : (blockRepeat hs hN).Levi 𝓀[F] := fun i =>
    q ⟨i, by have := i.isLt; change (i : ℕ) < e * 1 at this; omega⟩
  obtain ⟨g, hg⟩ := IntegralReduction.reduction_surjective (ValuativeRel.valuation F).integer m
    ((blockRepeat hs hN).leviInParabolic 𝓀[F] ℓ : GeneralLinear (m + 1) 𝓀[F])
  have hJ : (g : GL (Fin (m + 1)) F) ∈ J0 F (blkOf (blockRepeat hs hN)) := by
    refine (red_mem_parabolic_iff g).mp ?_
    change IntegralReduction.reduction _ m g ∈ _
    rw [hg]
    exact ((blockRepeat hs hN).leviInParabolic 𝓀[F] ℓ).2
  refine ⟨⟨g, hJ⟩, ?_⟩
  have hred : redJ0 (blockRepeat hs hN) ⟨g, hJ⟩ = (blockRepeat hs hN).leviInParabolic 𝓀[F] ℓ := by
    apply Subtype.ext
    rw [coe_redJ0]
    exact hg
  funext j
  change (blockRepeat hs hN).leviProjection 𝓀[F] (redJ0 _ ⟨g, hJ⟩) (blockRepeatIndex hs hN j) =
    q j
  rw [hred, BlockShape.leviProjection_section]
  rfl

omit [Field F] [ValuativeRel F] in
private theorem lex_lt_iff {t A B x y : ℕ} (hx : x < t) (hy : y < t) :
    B * t + y < A * t + x ↔ B < A ∨ (B = A ∧ y < x) := by
  rcases lt_trichotomy B A with h | h | h
  · have : (B + 1) * t ≤ A * t := Nat.mul_le_mul_right _ h
    rw [add_one_mul] at this
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · subst h
    constructor
    · intro h'; exact Or.inr ⟨rfl, by omega⟩
    · rintro (h' | ⟨_, h'⟩)
      · omega
      · omega
  · have : (A + 1) * t ≤ B * t := Nat.mul_le_mul_right _ h
    rw [add_one_mul] at this
    constructor
    · intro h'; omega
    · rintro (h' | ⟨h', _⟩) <;> omega

/-- The parahoric subgroup of `α^e` lies in that of `(s)^e`. -/
theorem J0_repeatShape_le_blockRepeat (α : BlockShape s) :
    J0 F (blkOf (repeatShape α e (m + 1) hN)) ≤ J0 F (blkOf (blockRepeat hs hN)) := by
  intro g hg
  have hK := J0_le_Kint _ hg
  rw [← red_mem_parabolic_iff (⟨g, hK⟩ : Kint F m), Langlands.Geometric.mem_parabolic_iff_blockIndex] at hg ⊢
  intro a b hab
  apply hg
  rw [Fin.lt_def, blockIndex_blockRepeat, blockIndex_blockRepeat] at hab
  rw [Fin.lt_def, blockIndex_repeatShape α e (m + 1) hN hs,
    blockIndex_repeatShape α e (m + 1) hN hs]
  exact (lex_lt_iff (blockIndex α _).isLt (blockIndex α _).isLt).mpr (Or.inl hab)

include hs in
private theorem blockCoord_div (j : Fin e) (a : Fin s) :
    (blockCoord hN j a : ℕ) / s = j := by
  rw [coe_blockCoord, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt a.isLt,
    Nat.zero_add]

private theorem blockCoord_mod (j : Fin e) (a : Fin s) :
    (blockCoord hN j a : ℕ) % s = a := by
  rw [coe_blockCoord, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]

/-- **The parahoric subgroup of `α^e` is the preimage of `P_α(k)^e`.** -/
theorem mem_J0_repeatShape_iff (α : BlockShape s) (g : J0 F (blkOf (blockRepeat hs hN))) :
    (g : GL (Fin (m + 1)) F) ∈ J0 F (blkOf (repeatShape α e (m + 1) hN)) ↔
      ∀ j, blockLeviReduction hs hN g j ∈ α.parabolic 𝓀[F] := by
  have hK := J0_le_Kint _ g.2
  have hC : ∀ a b : Fin (m + 1), (b : ℕ) / s < (a : ℕ) / s →
      red F m ⟨g, hK⟩ a b = 0 := by
    have := (red_mem_parabolic_iff (⟨g, hK⟩ : Kint F m)).mpr g.2
    rw [Langlands.Geometric.mem_parabolic_iff_blockIndex] at this
    intro a b hab
    apply this
    rw [Fin.lt_def, blockIndex_blockRepeat, blockIndex_blockRepeat]
    exact hab
  rw [← red_mem_parabolic_iff (⟨g, hK⟩ : Kint F m), Langlands.Geometric.mem_parabolic_iff_blockIndex]
  simp_rw [Langlands.Geometric.mem_parabolic_iff_blockIndex]
  constructor
  · intro h j a b hab
    rw [blockLeviReduction_apply, ← red_apply_resF ⟨(g : GL (Fin (m + 1)) F), hK⟩]
    apply h
    rw [Fin.lt_def, blockIndex_repeatShape α e (m + 1) hN hs,
      blockIndex_repeatShape α e (m + 1) hN hs]
    refine (lex_lt_iff (blockIndex α _).isLt (blockIndex α _).isLt).mpr (Or.inr ⟨?_, ?_⟩)
    · rw [blockCoord_div hs hN j a, blockCoord_div hs hN j b]
    · have ha : (⟨(blockCoord hN j a : ℕ) % s, Nat.mod_lt _ hs⟩ : Fin s) = a :=
        Fin.ext (blockCoord_mod hN j a)
      have hb : (⟨(blockCoord hN j b : ℕ) % s, Nat.mod_lt _ hs⟩ : Fin s) = b :=
        Fin.ext (blockCoord_mod hN j b)
      rw [ha, hb]
      exact hab
  · intro h a b hab
    rw [Fin.lt_def, blockIndex_repeatShape α e (m + 1) hN hs,
      blockIndex_repeatShape α e (m + 1) hN hs,
      lex_lt_iff (blockIndex α _).isLt (blockIndex α _).isLt] at hab
    rcases hab with hq | ⟨hq, hlt⟩
    · exact hC a b hq
    · have hj : (a : ℕ) / s < e := by
        rw [Nat.div_lt_iff_lt_mul hs, hN]
        exact a.isLt
      set j : Fin e := ⟨(a : ℕ) / s, hj⟩
      have ha : a = blockCoord hN j ⟨(a : ℕ) % s, Nat.mod_lt _ hs⟩ := by
        apply Fin.ext
        rw [coe_blockCoord]
        exact (Nat.div_add_mod' _ _).symm
      have hb : b = blockCoord hN j ⟨(b : ℕ) % s, Nat.mod_lt _ hs⟩ := by
        apply Fin.ext
        rw [coe_blockCoord]
        change (b : ℕ) = (a : ℕ) / s * s + (b : ℕ) % s
        rw [← hq]
        exact (Nat.div_add_mod' _ _).symm
      have := h j ⟨(a : ℕ) % s, Nat.mod_lt _ hs⟩ ⟨(b : ℕ) % s, Nat.mod_lt _ hs⟩ hlt
      rw [blockLeviReduction_apply, ← ha, ← hb] at this
      rw [red_apply_resF]
      exact this

/-! ### Conjugation by powers of `ζ` -/

section Rotation

variable {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- The coordinate shift by `r` is injective. -/
theorem shiftCoord_injective {r : ℕ} (hr : r ≤ m + 1) : Function.Injective (shiftCoord hr) :=
  Finite.injective_iff_surjective.mpr (shiftCoord_surjective hr)

/-- The entries of `ζ^r g ζ^{-r}` for `r ≤ m + 1`:
`(ζ^r g ζ^{-r})_{x y} = ϖ^{ε_x - ε_y} g_{x + r, y + r}`, with coordinates shifted modulo `m + 1`
and `ε_x = 1` exactly when the shift of `x` wraps around. -/
theorem iwahoriRotation_pow_conj_apply {r : ℕ} (hr : r ≤ m + 1) (g : GL (Fin (m + 1)) F)
    (x y : Fin (m + 1)) :
    (iwahoriRotation hϖ m ^ r * g * (iwahoriRotation hϖ m ^ r)⁻¹ : GL (Fin (m + 1)) F) x y =
      (ϖ : F) ^ (shiftExponent r x - shiftExponent r y) *
        g (shiftCoord hr x) (shiftCoord hr y) := by
  have hπ := coe_uniformizer_ne_zero hϖ
  have hmul : ∀ v : Fin (m + 1) → F,
      ((iwahoriRotation hϖ m ^ r : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ
        v = fun k => (ϖ : F) ^ shiftExponent r k * v (shiftCoord hr k) := by
    intro v
    funext k
    rw [← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.coe_toLin, map_pow,
      toLin_iwahoriRotation]
    exact rotationUnit_pow_apply hϖ hr v k
  have hinv : (((iwahoriRotation hϖ m ^ r)⁻¹ : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ Pi.single y 1 =
        (ϖ : F) ^ (-shiftExponent r y) • Pi.single (shiftCoord hr y) 1 := by
    have h1 : ((iwahoriRotation hϖ m ^ r : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ
          ((ϖ : F) ^ (-shiftExponent r y) • Pi.single (shiftCoord hr y) 1) = Pi.single y 1 := by
      rw [hmul]
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = y
      · subst hk
        rw [Pi.single_eq_same, Pi.single_eq_same, mul_one, ← zpow_add₀ hπ, add_neg_cancel,
          zpow_zero]
      · rw [Pi.single_eq_of_ne ((shiftCoord_injective hr).ne hk), Pi.single_eq_of_ne hk,
          mul_zero, mul_zero]
    rw [← h1, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  calc (iwahoriRotation hϖ m ^ r * g * (iwahoriRotation hϖ m ^ r)⁻¹ : GL (Fin (m + 1)) F) x y
      = (((iwahoriRotation hϖ m ^ r * g * (iwahoriRotation hϖ m ^ r)⁻¹ : GL (Fin (m + 1)) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ Pi.single y 1) x := by
        rw [Matrix.mulVec_single_one]
        rfl
    _ = (((iwahoriRotation hϖ m ^ r : GL (Fin (m + 1)) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ
            ((((iwahoriRotation hϖ m ^ r)⁻¹ : GL (Fin (m + 1)) F) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ Pi.single y 1))) x := by
        rw [Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = _ := by
        rw [hinv, Matrix.mulVec_smul, Matrix.mulVec_single_one, hmul]
        simp only [Pi.smul_apply, smul_eq_mul]
        show _ * (_ * (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (shiftCoord hr x)
          (shiftCoord hr y)) = _
        rw [zpow_sub₀ hπ, _root_.zpow_neg, div_eq_mul_inv]
        ring

private theorem blockCoord_add_lt_iff (j : Fin e) (a : Fin s) :
    (blockCoord hN j a : ℕ) + s < m + 1 ↔ (j : ℕ) + 1 < e := by
  rw [coe_blockCoord, ← hN]
  have ha := a.isLt
  constructor
  · intro h
    by_contra h'
    have : e * s ≤ ((j : ℕ) + 1) * s := Nat.mul_le_mul_right _ (by omega)
    rw [add_one_mul] at this
    omega
  · intro h
    have : ((j : ℕ) + 2) * s ≤ e * s := Nat.mul_le_mul_right _ (by omega)
    rw [show ((j : ℕ) + 2) * s = j * s + s + s by ring] at this
    omega

/-- Shifting by `s` coordinates moves position `a` of block `j` of `(s)^e` to position `a` of
the next block, cyclically. -/
theorem shiftCoord_blockCoord (hs' : s ≤ m + 1) (j : Fin e) (a : Fin s) :
    shiftCoord hs' (blockCoord hN j a) = blockCoord hN (finRotate e j) a := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by have := j.isLt; omega⟩
  have hlt := blockCoord_add_lt_iff hN j a
  have h1 : (e' + 1) * s = e' * s + s := add_one_mul _ _
  have hjle := j.isLt
  apply Fin.ext
  rw [coe_shiftCoord, coe_blockCoord, coe_blockCoord, coe_finRotate]
  rw [coe_blockCoord] at hlt
  split_ifs with h2 h3 h3
  · exfalso
    rw [h3, Fin.val_last] at h2
    omega
  · rw [add_one_mul]
    omega
  · rw [h3, Fin.val_last]
    omega
  · exfalso
    have hj : (j : ℕ) ≠ e' := fun h => h3 (Fin.ext (by rw [h, Fin.val_last]))
    exact h2 (hlt.mpr (by omega))

theorem shiftExponent_blockCoord (j : Fin e) (a b : Fin s) :
    shiftExponent s (blockCoord hN j a) = shiftExponent s (blockCoord hN j b) := by
  unfold shiftExponent
  rw [if_congr (blockCoord_add_lt_iff hN j a) rfl rfl,
    if_congr (blockCoord_add_lt_iff hN j b) rfl rfl]

include hN in
theorem blockSize_le : s ≤ m + 1 := by
  rw [← hN]
  exact Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN)

/-- **Conjugation by `ζ^s` rotates the diagonal blocks**: block `j` of the reduction of
`ζ^s g ζ^{-s}` is block `j + 1` (modulo `e`) of the reduction of `g`. -/
theorem blockLeviReduction_rotation (g h : J0 F (blkOf (blockRepeat hs hN)))
    (hh : (h : GL (Fin (m + 1)) F) =
      iwahoriRotation hϖ m ^ s * g * (iwahoriRotation hϖ m ^ s)⁻¹) :
    blockLeviReduction hs hN h = fun j => blockLeviReduction hs hN g (finRotate e j) := by
  have hs' := blockSize_le hN
  funext j
  apply Units.ext
  ext a b
  rw [blockLeviReduction_apply, blockLeviReduction_apply, hh,
    iwahoriRotation_pow_conj_apply hϖ hs', shiftExponent_blockCoord hN j a b, sub_self,
    zpow_zero, one_mul, shiftCoord_blockCoord hN hs', shiftCoord_blockCoord hN hs']

private theorem conj_pow_succ {G : Type*} [Group G] (z g : G) (s d : ℕ) :
    z ^ (s * (d + 1)) * g * (z ^ (s * (d + 1)))⁻¹ =
      z ^ s * (z ^ (s * d) * g * (z ^ (s * d))⁻¹) * (z ^ s)⁻¹ := by
  rw [show s * (d + 1) = s + s * d by ring, pow_add]
  simp only [_root_.mul_inv_rev, mul_assoc]

end Rotation

section LocalField

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- Conjugation by `ζ^{s d}` preserves the parahoric subgroup of `α^e`. -/
theorem iwahoriRotation_pow_mul_conj_mem_J0_repeatShape_iff (α : BlockShape s) (d : ℕ)
    (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hϖ m ^ (s * d) * g * (iwahoriRotation hϖ m ^ (s * d))⁻¹ ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) ↔
      g ∈ J0 F (blkOf (repeatShape α e (m + 1) hN)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [conj_pow_succ, iwahoriRotation_pow_conj_mem_J0_repeatShape_iff hϖ α e hN, ih]

/-- Conjugation by `ζ^{s d}` rotates the diagonal blocks by `d` steps. -/
theorem blockLeviReduction_rotation_pow (d : ℕ) (g h : J0 F (blkOf (blockRepeat hs hN)))
    (hh : (h : GL (Fin (m + 1)) F) =
      iwahoriRotation hϖ m ^ (s * d) * g * (iwahoriRotation hϖ m ^ (s * d))⁻¹) :
    blockLeviReduction hs hN h = fun j => blockLeviReduction hs hN g ((finRotate e ^ d) j) := by
  induction d generalizing h with
  | zero =>
    have : h = g := Subtype.ext (by simpa using hh)
    subst this
    funext j
    simp
  | succ d ih =>
    let h' : J0 F (blkOf (blockRepeat hs hN)) :=
      ⟨iwahoriRotation hϖ m ^ (s * d) * g * (iwahoriRotation hϖ m ^ (s * d))⁻¹,
        (iwahoriRotation_pow_mul_conj_mem_J0_repeatShape_iff hN hϖ _ d g).mpr g.2⟩
    have h1 := ih h' rfl
    have h2 := blockLeviReduction_rotation hs hN hϖ h' h (by rw [hh, conj_pow_succ])
    rw [h2, h1]
    funext j
    rw [pow_succ, Equiv.Perm.mul_apply]

end LocalField

/-- The reduction step of Waldspurger V 7 (with the parahoric subgroups of IV 1): for a
nonarchimedean local field `K` and `m + 1 = e s`, the diagonal-block reduction
`I_{(s)^e} → GL_s(k)^e`
(1) sends `g` to the residues of the entries of its diagonal blocks of size `s`;
(2) is surjective;
(3) for every block shape `α` of `s`, `I_{α^e} ⊆ I_{(s)^e}`, and `I_{α^e}` is the preimage of
`P_α(k)^e`;
(4) carries conjugation by `ζ^{s d}` to the cyclic rotation of the blocks by `d` steps. -/
def ParahoricBlockReductionStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K]) (hπ : Irreducible π) (m s e : ℕ) (hs : 0 < s) (hN : e * s = m + 1),
    (∀ (g : J0 K (blkOf (blockRepeat hs hN))) (j : Fin e) (a b : Fin s),
      (blockLeviReduction hs hN g j : Matrix (Fin s) (Fin s) 𝓀[K]) a b =
        resF ((g : GL (Fin (m + 1)) K) (blockCoord hN j a) (blockCoord hN j b))) ∧
    Function.Surjective (blockLeviReduction (F := K) hs hN) ∧
    (∀ α : BlockShape s,
      J0 K (blkOf (repeatShape α e (m + 1) hN)) ≤ J0 K (blkOf (blockRepeat hs hN)) ∧
      ∀ g : J0 K (blkOf (blockRepeat hs hN)),
        (g : GL (Fin (m + 1)) K) ∈ J0 K (blkOf (repeatShape α e (m + 1) hN)) ↔
          ∀ j, blockLeviReduction hs hN g j ∈ α.parabolic 𝓀[K]) ∧
    ∀ (d : ℕ) (g h : J0 K (blkOf (blockRepeat hs hN))),
      (h : GL (Fin (m + 1)) K) =
          iwahoriRotation hπ m ^ (s * d) * g * (iwahoriRotation hπ m ^ (s * d))⁻¹ →
        blockLeviReduction hs hN h = fun j => blockLeviReduction hs hN g ((finRotate e ^ d) j)

theorem parahoricBlockReduction : ParahoricBlockReductionStatement.{u} := by
  intro K _ _ _ _ π hπ m s e hs hN
  exact ⟨blockLeviReduction_apply hs hN, blockLeviReduction_surjective hs hN,
    fun α => ⟨J0_repeatShape_le_blockRepeat hs hN α, mem_J0_repeatShape_iff hs hN α⟩,
    fun d g h hh => blockLeviReduction_rotation_pow hs hN hπ d g h hh⟩

end Langlands.BaseChange
