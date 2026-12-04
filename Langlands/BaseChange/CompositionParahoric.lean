import Langlands.BushnellKutzko.SplitTypeJacquet.BlockChain
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction
import Langlands.BushnellKutzko.LatticeChainGradedMatrices
import Langlands.BushnellKutzko.NormalizerProof
import Langlands.Group.GL.SingletonBlocks

/-! # Parahoric subgroups of block shapes and the rotation normalizing the Iwahori subgroup

Waldspurger's lattice chain of an ordered block shape, the identification of its unit group with
the preimage of the standard parabolic subgroup over the residue field, and the element `ζ`
whose powers normalize the parahoric subgroups of periodic block shapes. -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}

/-! ### The lattice chain of a block shape -/

section Composition

variable (B : BlockShape (m + 1))

/-- The jump of a coordinate in the lattice chain of a block shape: the number of blocks after
the block containing it. -/
def compositionJump (k : Fin (m + 1)) : Fin B.length :=
  (blockIndex B k).rev

theorem compositionJump_surjective : Function.Surjective (compositionJump B) := by
  intro j
  refine ⟨B.index j.rev ⟨0, B.positive j.rev⟩, ?_⟩
  simp only [compositionJump, blockIndex_index, Fin.rev_rev]

private theorem length_pos_of_succ : 0 < B.length :=
  (blockIndex B 0).pos

theorem coe_compositionJump (k : Fin (m + 1)) :
    ((compositionJump B k : ℕ) : ℤ) = (B.length : ℤ) - 1 - (blockIndex B k : ℕ) := by
  have h := (blockIndex B k).isLt
  rw [compositionJump, Fin.val_rev]
  omega

/-- Waldspurger's lattice chain `L^α` of the block shape `α = B` (*Sur les intégrales orbitales
tordues pour les groupes linéaires*, I 7): for `0 ≤ i < t` the lattice `L^α_i` consists of the
vectors with integral coordinates whose coordinates in the last `i` blocks lie in the maximal
ideal, and `L^α_{i + t} = ϖ L^α_i`. -/
def compositionChain : LatticeChain 𝒪[F] F (Fin (m + 1) → F) :=
  LatticeChain.blockChain hϖ (compositionJump B) (length_pos_of_succ B)
    (compositionJump_surjective B)

theorem period_compositionChain : (compositionChain hϖ B).period = B.length :=
  LatticeChain.period_blockChain hϖ _ _ _

theorem mem_compositionChain (i : ℤ) (v : Fin (m + 1) → F) :
    v ∈ (compositionChain hϖ B).lattice i ↔
      ∀ k, v k ≠ 0 → i ≤ (compositionJump B k : ℕ) + (B.length : ℤ) * ordOf hϖ (v k) :=
  LatticeChain.mem_blockChain hϖ _ _ _ i v

private theorem ordOf_one : ordOf hϖ (1 : F) = 0 := by
  simpa using ordOf_zpow hϖ 0

/-- The standard basis splits the chain of a block shape. -/
theorem compositionChain_splits :
    (compositionChain hϖ B).Splits (Pi.basisFun F (Fin (m + 1))) := by
  intro c i hc k
  have hsum : (∑ l, c l • Pi.basisFun F (Fin (m + 1)) l) = c := by
    simpa [Pi.basisFun_repr] using (Pi.basisFun F (Fin (m + 1))).sum_repr c
  rw [hsum, mem_compositionChain] at hc
  rw [mem_compositionChain]
  intro l hl
  have hlk : l = k := by
    by_contra h
    exact hl (by simp [Pi.basisFun_apply, h])
  subst hlk
  have hval : (c l • Pi.basisFun F (Fin (m + 1)) l) l = c l := by
    simp [Pi.basisFun_apply]
  rw [hval] at hl ⊢
  exact hc l hl

/-- The index of a standard basis vector in the chain of a block shape is its jump. -/
theorem index_basisFun_compositionChain (k : Fin (m + 1)) :
    (compositionChain hϖ B).index hϖ (Pi.basisFun F (Fin (m + 1)) k) =
      (compositionJump B k : ℕ) := by
  have hne : Pi.basisFun F (Fin (m + 1)) k ≠ 0 := (Pi.basisFun F _).ne_zero k
  apply (compositionChain hϖ B).index_eq_of_forall hϖ hne
  intro j
  rw [mem_compositionChain]
  constructor
  · intro h
    have h' := h k (by simp [Pi.basisFun_apply])
    simpa [Pi.basisFun_apply, ordOf_one hϖ] using h'
  · intro h l hl
    have hlk : l = k := by
      by_contra h'
      exact hl (by simp [Pi.basisFun_apply, h'])
    subst hlk
    simpa [Pi.basisFun_apply, ordOf_one hϖ] using h

theorem compositionJump_lt_iff (p q : Fin (m + 1)) :
    ((compositionJump B p : ℕ) : ℤ) < ((compositionJump B q : ℕ) : ℤ) ↔
      blkOf B q < blkOf B p := by
  simp only [compositionJump, blkOf, Nat.cast_lt, Fin.val_fin_lt, Fin.rev_lt_rev]

private theorem exists_integer_iff (x : F) (P : Prop) :
    (∃ a : 𝒪[F], (a : F) = x ∧ (P → a ∈ 𝓂[F])) ↔
      valuation F x ≤ 1 ∧ (P → valuation F x < 1) := by
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ⟨(Valuation.mem_integer_iff _ _).mp a.2,
      fun hP => (valuation F).mem_maximalIdeal_iff.mp (ha hP)⟩
  · rintro ⟨hx, hP⟩
    exact ⟨⟨x, (Valuation.mem_integer_iff _ _).mpr hx⟩, rfl,
      fun h => (valuation F).mem_maximalIdeal_iff.mpr (hP h)⟩

/-- The order of the chain of a block shape consists of the integral matrices whose entries below
the block diagonal lie in the maximal ideal. -/
theorem mulVecLin_mem_order_compositionChain_iff (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Matrix.mulVecLin X ∈ (compositionChain hϖ B).order ↔ InOrd (blkOf B) X := by
  have hν : ∀ k, 0 ≤ (compositionChain hϖ B).index hϖ (Pi.basisFun F (Fin (m + 1)) k) ∧
      (compositionChain hϖ B).index hϖ (Pi.basisFun F (Fin (m + 1)) k) <
        (compositionChain hϖ B).period := by
    intro k
    rw [index_basisFun_compositionChain, period_compositionChain]
    exact ⟨by positivity, by exact_mod_cast (compositionJump B k).isLt⟩
  rw [LatticeChain.mem_order_iff_mem_endFiltration,
    (compositionChain hϖ B).mem_endFiltration_iff_integral_entries hϖ
      (Pi.basisFun F (Fin (m + 1))) (compositionChain_splits hϖ B) hν le_rfl zero_le_one,
    LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  simp only [index_basisFun_compositionChain, add_zero, compositionJump_lt_iff,
    exists_integer_iff]
  rfl

/-- The unit group `U(𝔄)` of the order of the chain of a block shape, in standard coordinates,
is `J0 F (blkOf B)`. -/
theorem toLin_mem_unitFiltration_zero_compositionChain_iff (g : GL (Fin (m + 1)) F) :
    Matrix.GeneralLinearGroup.toLin g ∈ (compositionChain hϖ B).unitFiltration 0 ↔
      g ∈ J0 F (blkOf B) := by
  have hinv : (Matrix.GeneralLinearGroup.toLin g)⁻¹ = Matrix.GeneralLinearGroup.toLin g⁻¹ :=
    (map_inv _ _).symm
  rw [LatticeChain.mem_unitFiltration_zero, hinv, Matrix.GeneralLinearGroup.coe_toLin,
    Matrix.GeneralLinearGroup.coe_toLin, mulVecLin_mem_order_compositionChain_iff,
    mulVecLin_mem_order_compositionChain_iff]
  rfl

/-- Waldspurger's parahoric subgroup `I_α` (IV 1): the unit group of the chain `L^α` is the
preimage in `GL_{m+1}(𝔬)` of the standard parabolic subgroup `P_α` over the residue field. -/
theorem toLin_mem_unitFiltration_zero_compositionChain_iff_red (g : GL (Fin (m + 1)) F) :
    Matrix.GeneralLinearGroup.toLin g ∈ (compositionChain hϖ B).unitFiltration 0 ↔
      ∃ h : g ∈ Kint F m, red F m ⟨g, h⟩ ∈ B.parabolic 𝓀[F] := by
  rw [toLin_mem_unitFiltration_zero_compositionChain_iff]
  constructor
  · intro hg
    exact ⟨J0_le_Kint _ hg, (red_mem_parabolic_iff ⟨g, J0_le_Kint _ hg⟩).mpr hg⟩
  · rintro ⟨h, hred⟩
    exact (red_mem_parabolic_iff ⟨g, h⟩).mp hred

end Composition

/-! ### The rotation `ζ` -/

section Rotation

variable (m)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The coordinate weights of `ζ`: the uniformizer at the last coordinate, one elsewhere. -/
def rotationWeight (ϖ : 𝒪[F]) (k : Fin (m + 1)) : F :=
  if k = Fin.last m then (ϖ : F) else 1

variable {m}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem rotationWeight_ne_zero (k : Fin (m + 1)) : rotationWeight m ϖ k ≠ 0 := by
  unfold rotationWeight
  split_ifs
  · exact coe_uniformizer_ne_zero hϖ
  · exact one_ne_zero

variable (m)

/-- Waldspurger's element `ζ` (IV 1) as a linear automorphism of `F^{m+1}`: it sends `e_0` to
`ϖ e_m` and `e_l` to `e_{l-1}` for `l ≥ 1`, so `(ζ v)_k = v_{k+1}` for `k < m` and
`(ζ v)_m = ϖ v_0`. -/
def rotationEquiv : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F) where
  toFun v k := rotationWeight m ϖ k * v (finRotate (m + 1) k)
  invFun w k := (rotationWeight m ϖ ((finRotate (m + 1)).symm k))⁻¹ *
    w ((finRotate (m + 1)).symm k)
  map_add' v w := by
    funext k
    simp [mul_add]
  map_smul' c v := by
    funext k
    simp [mul_left_comm]
  left_inv v := by
    funext k
    simp only [Equiv.apply_symm_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (rotationWeight_ne_zero hϖ _), one_mul]
  right_inv w := by
    funext k
    simp only [Equiv.symm_apply_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (rotationWeight_ne_zero hϖ _), one_mul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rotationEquiv_apply (v : Fin (m + 1) → F) (k : Fin (m + 1)) :
    rotationEquiv hϖ m v k = rotationWeight m ϖ k * v (finRotate (m + 1) k) :=
  rfl

/-- `ζ` as a unit of `End_F(F^{m+1})`. -/
def rotationUnit : (Module.End F (Fin (m + 1) → F))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (rotationEquiv hϖ m)

/-- Waldspurger's element `ζ ∈ GL_{m+1}(F)`, with ones on the superdiagonal and `ϖ` in the lower
left corner. -/
def iwahoriRotation : GL (Fin (m + 1)) F :=
  Matrix.GeneralLinearGroup.toLin.symm (rotationUnit hϖ m)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem toLin_iwahoriRotation :
    Matrix.GeneralLinearGroup.toLin (iwahoriRotation hϖ m) = rotationUnit hϖ m :=
  MulEquiv.apply_symm_apply _ _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rotationUnit_apply (v : Fin (m + 1) → F) :
    (rotationUnit hϖ m : Module.End F (Fin (m + 1) → F)) v = rotationEquiv hϖ m v :=
  rfl

variable {m}

/-- The coordinate shift by `s ≤ m + 1` modulo `m + 1`. -/
def shiftCoord {s : ℕ} (hs : s ≤ m + 1) (k : Fin (m + 1)) : Fin (m + 1) :=
  ⟨if (k : ℕ) + s < m + 1 then k + s else k + s - (m + 1), by
    split_ifs with h
    · exact h
    · have := k.isLt
      omega⟩

theorem coe_shiftCoord {s : ℕ} (hs : s ≤ m + 1) (k : Fin (m + 1)) :
    (shiftCoord hs k : ℕ) = if (k : ℕ) + s < m + 1 then k + s else k + s - (m + 1) :=
  rfl

/-- The exponent of the uniformizer in a coordinate of `ζ^s v`. -/
def shiftExponent (s : ℕ) (k : Fin (m + 1)) : ℤ :=
  if (k : ℕ) + s < m + 1 then 0 else 1

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The coordinates of `ζ^s v` for `s ≤ m + 1`. -/
theorem rotationUnit_pow_apply {s : ℕ} (hs : s ≤ m + 1) (v : Fin (m + 1) → F)
    (k : Fin (m + 1)) :
    ((rotationUnit hϖ m ^ s : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) v k =
      (ϖ : F) ^ shiftExponent s k * v (shiftCoord hs k) := by
  induction s generalizing v with
  | zero =>
    have hk : shiftCoord hs k = k := by
      apply Fin.ext
      rw [coe_shiftCoord]
      have := k.isLt
      split_ifs <;> omega
    simp [shiftExponent, hk, k.isLt]
  | succ s ih =>
    have hs' : s ≤ m + 1 := by omega
    rw [pow_succ, Units.val_mul, Module.End.mul_apply, ih hs', rotationUnit_apply,
      rotationEquiv_apply]
    have hπ := coe_uniformizer_ne_zero hϖ
    have hjv := coe_shiftCoord hs' k
    have hkv := coe_shiftCoord hs k
    have hk := k.isLt
    by_cases hlast : shiftCoord hs' k = Fin.last m
    · have hjm : (shiftCoord hs' k : ℕ) = m := by rw [hlast, Fin.val_last]
      have hrot : finRotate (m + 1) (shiftCoord hs' k) = shiftCoord hs k := by
        rw [hlast, finRotate_last]
        apply Fin.ext
        rw [Fin.val_zero, hkv]
        split_ifs at hjv ⊢ <;> omega
      rw [hrot, rotationWeight, ite_eq_left hlast, ← mul_assoc]
      congr 1
      rw [← zpow_add_one₀ hπ]
      congr 1
      unfold shiftExponent
      split_ifs at hjv ⊢ <;> omega
    · have hjm : (shiftCoord hs' k : ℕ) < m := by
        have := (shiftCoord hs' k).isLt
        have hne : (shiftCoord hs' k : ℕ) ≠ m := fun h =>
          hlast (Fin.ext (by rw [h, Fin.val_last]))
        omega
      have hrot : finRotate (m + 1) (shiftCoord hs' k) = shiftCoord hs k := by
        apply Fin.ext
        rw [coe_finRotate_of_ne_last hlast, hkv]
        split_ifs at hjv ⊢ <;> omega
      rw [hrot, rotationWeight, ite_eq_right hlast, one_mul]
      congr 2
      unfold shiftExponent
      split_ifs at hjv ⊢ <;> omega

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `ζ^{m+1} = ϖ`. -/
theorem rotationUnit_pow_card (v : Fin (m + 1) → F) :
    ((rotationUnit hϖ m ^ (m + 1) : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) v = (ϖ : F) • v := by
  funext k
  rw [rotationUnit_pow_apply hϖ le_rfl]
  have hk : shiftCoord (m := m) le_rfl k = k := by
    apply Fin.ext
    rw [coe_shiftCoord]
    have := k.isLt
    split_ifs <;> omega
  have he : shiftExponent (m := m) (m + 1) k = 1 := by
    unfold shiftExponent
    rw [ite_eq_right (by omega)]
  rw [hk, he, zpow_one, Pi.smul_apply, smul_eq_mul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `ζ^{m+1}` is the scalar matrix `ϖ`. -/
theorem coe_iwahoriRotation_pow_card :
    ((iwahoriRotation hϖ m ^ (m + 1) : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) = (ϖ : F) • 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply', ← Matrix.GeneralLinearGroup.coe_toLin, map_pow,
    toLin_iwahoriRotation, rotationUnit_pow_card, Matrix.toLin'_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec]

end Rotation

/-! ### Powers of `ζ` normalize the parahoric subgroups of periodic block shapes -/

section Normalization

variable (C : BlockShape (m + 1)) {s t : ℕ} (hs : s ≤ m + 1)

/-- The block shape `C` is periodic under translation by `s` coordinates and `t` blocks: shifting
a coordinate by `s` inside `{0, …, m}` raises its block by `t`, and a shift that wraps around
lowers it by `C.length - t`. Waldspurger's `α^e` (IV 1), the shape `α ∈ 𝒫(n/e)` repeated `e`
times, has this property for `s = n/e` and `t` the number of blocks of `α`. -/
def IsShiftPeriodic (C : BlockShape (m + 1)) (s t : ℕ) : Prop :=
  (∀ k : Fin (m + 1), ∀ h : (k : ℕ) + s < m + 1,
      (blockIndex C ⟨k + s, h⟩ : ℕ) = blockIndex C k + t) ∧
    ∀ k : Fin (m + 1), m + 1 ≤ (k : ℕ) + s → ∀ h' : (k : ℕ) + s - (m + 1) < m + 1,
      (blockIndex C ⟨k + s - (m + 1), h'⟩ : ℕ) + C.length = blockIndex C k + t

include hs in
theorem compositionJump_shiftCoord (hper : IsShiftPeriodic C s t) (k : Fin (m + 1)) :
    ((compositionJump C k : ℕ) : ℤ) + C.length * shiftExponent s k =
      ((compositionJump C (shiftCoord hs k) : ℕ) : ℤ) + t := by
  rw [coe_compositionJump, coe_compositionJump]
  have hlt := (blockIndex C k).isLt
  have hlt' := (blockIndex C (shiftCoord hs k)).isLt
  unfold shiftExponent
  by_cases h : (k : ℕ) + s < m + 1
  · have hk : shiftCoord hs k = ⟨k + s, h⟩ := Fin.ext (by rw [coe_shiftCoord, ite_eq_left h])
    have h1 := hper.1 k h
    rw [hk] at hlt' ⊢
    rw [ite_eq_left h]
    push_cast [h1]
    ring
  · have h2 : m + 1 ≤ (k : ℕ) + s := by omega
    have h3 : (k : ℕ) + s - (m + 1) < m + 1 := by have := k.isLt; omega
    have hk : shiftCoord hs k = ⟨k + s - (m + 1), h3⟩ :=
      Fin.ext (by rw [coe_shiftCoord, ite_eq_right h])
    have h4 := hper.2 k h2 h3
    rw [hk] at hlt' ⊢
    rw [ite_eq_right h]
    have h5 : ((blockIndex C ⟨k + s - (m + 1), h3⟩ : ℕ) : ℤ) + C.length =
        (blockIndex C k : ℕ) + t := by exact_mod_cast h4
    linarith

theorem shiftCoord_surjective : Function.Surjective (shiftCoord hs) := by
  intro l
  have hl := l.isLt
  by_cases h : s ≤ (l : ℕ)
  · refine ⟨⟨l - s, by omega⟩, Fin.ext ?_⟩
    rw [coe_shiftCoord]
    simp only
    split_ifs <;> omega
  · refine ⟨⟨l + (m + 1) - s, by omega⟩, Fin.ext ?_⟩
    rw [coe_shiftCoord]
    simp only
    split_ifs <;> omega

include hs in
/-- `ζ^s` maps `L^C_{i}` onto `L^C_{i + t}`, as a membership criterion. -/
theorem rotationUnit_pow_mem_compositionChain_iff (hper : IsShiftPeriodic C s t) (i : ℤ)
    (v : Fin (m + 1) → F) :
    ((rotationUnit hϖ m ^ s : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) v ∈ (compositionChain hϖ C).lattice (i + t) ↔
      v ∈ (compositionChain hϖ C).lattice i := by
  have hπ := coe_uniformizer_ne_zero hϖ
  rw [mem_compositionChain, mem_compositionChain]
  simp only [rotationUnit_pow_apply hϖ hs]
  constructor
  · intro h l hl
    obtain ⟨k, rfl⟩ := shiftCoord_surjective hs l
    have h' := h k (mul_ne_zero (zpow_ne_zero _ hπ) hl)
    rw [ordOf_mul hϖ (zpow_ne_zero _ hπ) hl, ordOf_zpow, mul_add] at h'
    have hj := compositionJump_shiftCoord C hs hper k
    linarith
  · intro h k hk
    have hv : v (shiftCoord hs k) ≠ 0 := fun h0 => hk (by rw [h0, mul_zero])
    have h' := h (shiftCoord hs k) hv
    rw [ordOf_mul hϖ (zpow_ne_zero _ hπ) hv, ordOf_zpow, mul_add]
    have hj := compositionJump_shiftCoord C hs hper k
    linarith

include hs in
/-- `ζ^s` lies in the normalizer `𝔎(𝔄)` of the chain of a periodic block shape. -/
theorem rotationUnit_pow_mem_stabilizer (hper : IsShiftPeriodic C s t) :
    rotationUnit hϖ m ^ s ∈ (compositionChain hϖ C).stabilizer := by
  rw [LatticeChain.mem_stabilizer]
  intro i
  refine ⟨i + t, ?_⟩
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (rotationUnit_pow_mem_compositionChain_iff hϖ C hs hper i v).mpr hv
  · intro hw
    refine ⟨(((rotationUnit hϖ m ^ s)⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) :
      Module.End F (Fin (m + 1) → F)) w, ?_, ?_⟩
    · apply (rotationUnit_pow_mem_compositionChain_iff hϖ C hs hper i _).mp
      rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Module.End.one_apply]
      exact hw
    · change (((rotationUnit hϖ m ^ s : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) * (((rotationUnit hϖ m ^ s)⁻¹ :
          (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F))) w = w
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]

include hs in
/-- Waldspurger IV 1: `ζ^s` normalizes the parahoric subgroup `J0 F (blkOf C)` of a block shape
periodic under translation by `s` coordinates. -/
theorem iwahoriRotation_pow_conj_mem_J0_iff (hper : IsShiftPeriodic C s t)
    (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hϖ m ^ s * g * (iwahoriRotation hϖ m ^ s)⁻¹ ∈ J0 F (blkOf C) ↔
      g ∈ J0 F (blkOf C) := by
  have hnorm : rotationUnit hϖ m ^ s ∈
      Subgroup.normalizer ((compositionChain hϖ C).unitFiltration 0 :
        Set (Module.End F (Fin (m + 1) → F))ˣ) := by
    rw [((Langlands.BushnellKutzko.normalizer F (Fin (m + 1) → F)
      (compositionChain hϖ C)).2.2.1 0)]
    exact rotationUnit_pow_mem_stabilizer hϖ C hs hper
  rw [← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ C,
    ← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ C, map_mul, map_mul, map_inv,
    map_pow, toLin_iwahoriRotation]
  exact ((Subgroup.mem_set_normalizer_iff.mp hnorm) _).symm

/-! ### The Iwahori subgroup -/

omit hs in
private theorem blockIndex_singletons_coord (k : Fin (m + 1)) :
    blockIndex (BlockShape.singletons (m + 1)) k = k := by
  have h := blockIndex_index (BlockShape.singletons (m + 1)) k (0 : Fin 1)
  simpa only [BlockShape.singletons_index (n := m + 1) k (0 : Fin 1)] using h

/-- The shape with all blocks of size one, whose parahoric subgroup is the Iwahori subgroup, is
periodic under translation by `s` coordinates and `s` blocks, for every `s`. -/
theorem isShiftPeriodic_singletons : IsShiftPeriodic (BlockShape.singletons (m + 1)) s s := by
  refine ⟨fun k h => ?_, fun k h h' => ?_⟩
  · rw [blockIndex_singletons_coord, blockIndex_singletons_coord]
  · rw [blockIndex_singletons_coord, blockIndex_singletons_coord]
    change (k : ℕ) + s - (m + 1) + (m + 1) = (k : ℕ) + s
    omega

include hs in
/-- For `s ≤ m + 1`, `ζ^s` normalizes the Iwahori subgroup, the parahoric subgroup of the shape
with all blocks of size one. -/
theorem iwahoriRotation_pow_conj_mem_iwahori_iff (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hϖ m ^ s * g * (iwahoriRotation hϖ m ^ s)⁻¹ ∈
        J0 F (blkOf (BlockShape.singletons (m + 1))) ↔
      g ∈ J0 F (blkOf (BlockShape.singletons (m + 1))) :=
  iwahoriRotation_pow_conj_mem_J0_iff hϖ _ hs isShiftPeriodic_singletons g

end Normalization

/-! ### Summary statement -/

/-- The parahoric subgroups of block shapes and the rotation `ζ` (Waldspurger IV 1): for every
block shape `B` of `m + 1`, the unit group of the lattice chain of `B` is, in standard coordinates,
the parahoric subgroup `J0 F (blkOf B)`; `ζ^{m+1}` is the scalar matrix `ϖ`; and if `B` is
periodic under translation by `s ≤ m + 1` coordinates and `t` blocks, conjugation by `ζ^s`
preserves `J0 F (blkOf B)`. -/
def CompositionParahoricStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K]) (hπ : Irreducible π) (n : ℕ) (B : BlockShape (n + 1)),
    (∀ g : GL (Fin (n + 1)) K,
      Matrix.GeneralLinearGroup.toLin g ∈ (compositionChain hπ B).unitFiltration 0 ↔
        g ∈ J0 K (blkOf B)) ∧
    ((iwahoriRotation hπ n ^ (n + 1) : GL (Fin (n + 1)) K) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) K) = (π : K) • 1 ∧
    ∀ s t : ℕ, s ≤ n + 1 → IsShiftPeriodic B s t → ∀ g : GL (Fin (n + 1)) K,
      iwahoriRotation hπ n ^ s * g * (iwahoriRotation hπ n ^ s)⁻¹ ∈ J0 K (blkOf B) ↔
        g ∈ J0 K (blkOf B)

theorem compositionParahoric : CompositionParahoricStatement.{u} := by
  intro K _ _ _ _ π hπ n B
  exact ⟨toLin_mem_unitFiltration_zero_compositionChain_iff hπ B,
    coe_iwahoriRotation_pow_card hπ,
    fun _ _ hs hper g => iwahoriRotation_pow_conj_mem_J0_iff hπ B hs hper g⟩

end Langlands.BaseChange
