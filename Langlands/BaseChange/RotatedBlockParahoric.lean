import Langlands.Group.GL.AdjacentMergeShape
import Langlands.BaseChange.RepeatedBlockShape

/-! # Rotated block shapes and conjugation of parahoric subgroups by powers of `ζ`

Reading the blocks of a shape cyclically from block `i` gives a new shape. Conjugation by `ζ^a`,
where `a` is the number of coordinates in the first `i` blocks, carries the parahoric subgroup
of the shape to that of its rotation. For the repeated shapes `α^e` of Waldspurger the rotation
of `α^e` is `β^e` for the rotation `β` of `α`. -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

namespace RotatedBlockShape

/-- The cyclic shift `j ↦ j + i mod l` of `Fin l`. -/
def rotIdx (l i : ℕ) : Equiv.Perm (Fin l) :=
  Equiv.ofBijective (fun j => ⟨((j : ℕ) + i) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)
    (Finite.injective_iff_bijective.mp fun a b h => by
      have h' : ((a : ℕ) + i) % l = ((b : ℕ) + i) % l := congrArg Fin.val h
      have h'' := Nat.ModEq.add_right_cancel' i h'
      unfold Nat.ModEq at h''
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h''
      exact Fin.ext h'')

theorem coe_rotIdx (l i : ℕ) (j : Fin l) : (rotIdx l i j : ℕ) = ((j : ℕ) + i) % l := rfl

end RotatedBlockShape

open RotatedBlockShape RepeatedBlockShape

variable {n : ℕ}

/-- The block shape whose blocks are those of `C` read cyclically from block `i`: its block `j`
is block `j + i mod t` of `C`, where `t` is the number of blocks of `C`. -/
def rotateShape (C : BlockShape n) (i : ℕ) : BlockShape n where
  length := C.length
  size j := C.size (rotIdx C.length i j)
  positive _ := C.positive _
  sum_eq := (Equiv.sum_comp (rotIdx C.length i) C.size).trans C.sum_eq

/-- The block sizes of a rotated shape are a permutation of those of the shape. -/
theorem rotateShape_size_perm (C : BlockShape n) (i : ℕ) :
    (List.ofFn (rotateShape C i).size).Perm (List.ofFn C.size) :=
  Equiv.Perm.ofFn_comp_perm (rotIdx C.length i) C.size

/-- The starts of the blocks of a rotated shape, shifted by the start `C.startN i` of block `i`
of `C`, are the starts of the blocks of `C` from block `i` on, followed after the wrap by `n`
plus the starts of the first blocks of `C`. -/
theorem startN_rotateShape (C : BlockShape n) {i : ℕ} (hi : i ≤ C.length) :
    ∀ j ≤ C.length,
      (i + j ≤ C.length → (rotateShape C i).startN j + C.startN i = C.startN (i + j)) ∧
      (C.length ≤ i + j →
        (rotateShape C i).startN j + C.startN i = n + C.startN (i + j - C.length)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => by rw [startN_zero, zero_add, add_zero], fun h => ?_⟩
    have h1 : i + 0 - C.length = 0 := by omega
    rw [h1, startN_zero, startN_zero, zero_add, add_zero]
    exact C.startN_of_length_le (by omega)
  | succ j ih =>
    intro hj
    have hjl : j < C.length := hj
    obtain ⟨ih1, ih2⟩ := ih hjl.le
    have hR := (rotateShape C i).startN_succ ⟨j, hjl⟩
    have hsize : (rotateShape C i).size ⟨j, hjl⟩ = C.size (rotIdx C.length i ⟨j, hjl⟩) := rfl
    simp only at hR
    rw [hsize] at hR
    by_cases hij : i + j < C.length
    · have hk : rotIdx C.length i ⟨j, hjl⟩ = ⟨i + j, hij⟩ := by
        apply Fin.ext
        rw [coe_rotIdx]
        simp only
        rw [Nat.add_comm j i, Nat.mod_eq_of_lt hij]
      have hC := C.startN_succ ⟨i + j, hij⟩
      simp only at hC
      rw [hk] at hR
      have e1 := ih1 hij.le
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [hR, ← Nat.add_assoc, hC, ← e1]
        omega
      · have h2 : i + (j + 1) = C.length := by omega
        have h3 : i + (j + 1) - C.length = 0 := by omega
        rw [h3, startN_zero, add_zero, hR]
        have h4 : C.startN (i + j + 1) = n := by
          rw [show i + j + 1 = C.length by omega]
          exact C.startN_of_length_le le_rfl
        omega
    · have hlt : i + j - C.length < C.length := by omega
      have hk : rotIdx C.length i ⟨j, hjl⟩ = ⟨i + j - C.length, hlt⟩ := by
        apply Fin.ext
        rw [coe_rotIdx]
        simp only
        have h5 : j + i = (i + j - C.length) + C.length := by omega
        rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hC := C.startN_succ ⟨i + j - C.length, hlt⟩
      simp only at hC
      rw [hk] at hR
      have e2 := ih2 (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      have h6 : i + (j + 1) - C.length = i + j - C.length + 1 := by omega
      rw [h6, hC, hR]
      omega

/-- A coordinate `l` before the wrap: the coordinate `l + C.startN i` of `C` lies `i` blocks
further than `l` in the rotated shape. -/
theorem blockIndex_rotateShape_of_lt (C : BlockShape n) {i : ℕ} (hi : i ≤ C.length)
    (l : Fin n) (h : (l : ℕ) + C.startN i < n) :
    (blockIndex C ⟨l + C.startN i, h⟩ : ℕ) = blockIndex (rotateShape C i) l + i := by
  set b := blockIndex (rotateShape C i) l with hbdef
  obtain ⟨hb1, hb2⟩ := (rotateShape C i).blockIndex_spec l
  rw [← hbdef] at hb1 hb2
  have hbl : (b : ℕ) < C.length := b.isLt
  have hsucc := (rotateShape C i).startN_succ b
  rw [← hsucc] at hb2
  obtain ⟨f1, f2⟩ := startN_rotateShape C hi b hbl.le
  obtain ⟨g1, g2⟩ := startN_rotateShape C hi (b + 1) hbl
  by_cases hib : i + b + 1 ≤ C.length
  · have hlt : i + b < C.length := by omega
    have e1 := f1 (by omega)
    have e2 := g1 (by omega)
    have hC := C.startN_succ ⟨i + b, hlt⟩
    simp only at hC
    have hb : blockIndex C ⟨l + C.startN i, h⟩ = ⟨i + b, hlt⟩ := by
      rw [C.blockIndex_eq_iff]
      simp only
      rw [← hC, show i + b + 1 = i + (b + 1) by omega]
      omega
    rw [hb]
    simp only
    omega
  · have e1 := f2 (by omega)
    have := C.startN_le (i + b - C.length)
    omega

/-- A coordinate `l` after the wrap: the coordinate `l + C.startN i - n` of `C`, raised by the
number of blocks of `C`, lies `i` blocks further than `l` in the rotated shape. -/
theorem blockIndex_rotateShape_of_le (C : BlockShape n) {i : ℕ} (hi : i ≤ C.length)
    (l : Fin n) (h : n ≤ (l : ℕ) + C.startN i) (h' : (l : ℕ) + C.startN i - n < n) :
    (blockIndex C ⟨l + C.startN i - n, h'⟩ : ℕ) + C.length =
      blockIndex (rotateShape C i) l + i := by
  set b := blockIndex (rotateShape C i) l with hbdef
  obtain ⟨hb1, hb2⟩ := (rotateShape C i).blockIndex_spec l
  rw [← hbdef] at hb1 hb2
  have hbl : (b : ℕ) < C.length := b.isLt
  have hsucc := (rotateShape C i).startN_succ b
  rw [← hsucc] at hb2
  obtain ⟨f1, f2⟩ := startN_rotateShape C hi b hbl.le
  obtain ⟨g1, g2⟩ := startN_rotateShape C hi (b + 1) hbl
  by_cases hib : i + b + 1 ≤ C.length
  · have e2 := g1 (by omega)
    have := C.startN_le (i + (b + 1))
    omega
  · have hlt : i + b - C.length < C.length := by omega
    have e1 := f2 (by omega)
    have e2 := g2 (by omega)
    have hC := C.startN_succ ⟨i + b - C.length, hlt⟩
    simp only at hC
    have hb : blockIndex C ⟨l + C.startN i - n, h'⟩ = ⟨i + b - C.length, hlt⟩ := by
      rw [C.blockIndex_eq_iff]
      simp only
      rw [show i + (b + 1) - C.length = i + b - C.length + 1 by omega, hC] at e2
      omega
    rw [hb]
    simp only
    omega

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}

/-- The jumps of the rotated shape and of the shape agree after the shift by `C.startN i`
coordinates, up to the block offset `i` and the uniformizer exponent of the wrap. -/
theorem compositionJump_rotateShape (C : BlockShape (m + 1)) {i : ℕ} (hi : i ≤ C.length)
    (hs : C.startN i ≤ m + 1) (k : Fin (m + 1)) :
    ((compositionJump (rotateShape C i) k : ℕ) : ℤ) +
        C.length * shiftExponent (C.startN i) k =
      ((compositionJump C (shiftCoord hs k) : ℕ) : ℤ) + i := by
  rw [coe_compositionJump, coe_compositionJump]
  change ((C.length : ℕ) : ℤ) - 1 - _ + _ = _
  unfold shiftExponent
  by_cases h : (k : ℕ) + C.startN i < m + 1
  · have hk : shiftCoord hs k = ⟨k + C.startN i, h⟩ :=
      Fin.ext (by rw [coe_shiftCoord, ite_eq_left h])
    have h1 := blockIndex_rotateShape_of_lt C hi k h
    rw [hk, ite_eq_left h]
    push_cast [h1]
    ring
  · have h2 : m + 1 ≤ (k : ℕ) + C.startN i := by omega
    have h3 : (k : ℕ) + C.startN i - (m + 1) < m + 1 := by have := k.isLt; omega
    have hk : shiftCoord hs k = ⟨k + C.startN i - (m + 1), h3⟩ :=
      Fin.ext (by rw [coe_shiftCoord, ite_eq_right h])
    have h4 := blockIndex_rotateShape_of_le C hi k h2 h3
    rw [hk, ite_eq_right h]
    have h5 : ((blockIndex C ⟨k + C.startN i - (m + 1), h3⟩ : ℕ) : ℤ) + C.length =
        (blockIndex (rotateShape C i) k : ℕ) + i := by exact_mod_cast h4
    linarith

/-- If the jumps of `D` and `C` are related by the shift by `s` coordinates with block offset
`t`, then `ζ^s` maps `L^C_i` onto `L^D_{i+t}`, as a membership criterion. -/
theorem rotationUnit_pow_mem_compositionChain_iff_of_jump {C D : BlockShape (m + 1)} {s t : ℕ}
    (hs : s ≤ m + 1) (hlen : D.length = C.length)
    (hjump : ∀ k, ((compositionJump D k : ℕ) : ℤ) + C.length * shiftExponent s k =
      ((compositionJump C (shiftCoord hs k) : ℕ) : ℤ) + t)
    (i : ℤ) (v : Fin (m + 1) → F) :
    ((rotationUnit hϖ m ^ s : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) v ∈ (compositionChain hϖ D).lattice (i + t) ↔
      v ∈ (compositionChain hϖ C).lattice i := by
  have hπ := coe_uniformizer_ne_zero hϖ
  rw [mem_compositionChain, mem_compositionChain]
  simp only [rotationUnit_pow_apply hϖ hs]
  have hl : ((D.length : ℕ) : ℤ) = C.length := by exact_mod_cast hlen
  rw [hl]
  constructor
  · intro h l hl
    obtain ⟨k, rfl⟩ := shiftCoord_surjective hs l
    have h' := h k (mul_ne_zero (zpow_ne_zero _ hπ) hl)
    rw [ordOf_mul hϖ (zpow_ne_zero _ hπ) hl, ordOf_zpow, mul_add] at h'
    have hj := hjump k
    linarith
  · intro h k hk
    have hv : v (shiftCoord hs k) ≠ 0 := fun h0 => hk (by rw [h0, mul_zero])
    have h' := h (shiftCoord hs k) hv
    rw [ordOf_mul hϖ (zpow_ne_zero _ hπ) hv, ordOf_zpow, mul_add]
    have hj := hjump k
    linarith

/-- Under the same hypothesis, conjugation by `ζ^s` carries `J0 F (blkOf C)` onto
`J0 F (blkOf D)`. -/
theorem iwahoriRotation_pow_conj_mem_J0_iff_of_jump {C D : BlockShape (m + 1)} {s t : ℕ}
    (hs : s ≤ m + 1) (hlen : D.length = C.length)
    (hjump : ∀ k, ((compositionJump D k : ℕ) : ℤ) + C.length * shiftExponent s k =
      ((compositionJump C (shiftCoord hs k) : ℕ) : ℤ) + t)
    (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hϖ m ^ s * g * (iwahoriRotation hϖ m ^ s)⁻¹ ∈ J0 F (blkOf D) ↔
      g ∈ J0 F (blkOf C) := by
  rw [← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ D,
    ← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ C, map_mul, map_mul, map_inv,
    map_pow, toLin_iwahoriRotation]
  set Z := rotationUnit hϖ m ^ s with hZdef
  set G := Matrix.GeneralLinearGroup.toLin g
  have hZ := rotationUnit_pow_mem_compositionChain_iff_of_jump hϖ hs hlen hjump
  rw [← hZdef] at hZ
  have hZZ (w : Fin (m + 1) → F) :
      ((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F))
        ((Z : Module.End F (Fin (m + 1) → F)) w) = w := by
    rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Module.End.one_apply]
  have hZZ' (w : Fin (m + 1) → F) :
      (Z : Module.End F (Fin (m + 1) → F))
        (((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F)) w) = w := by
    rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Module.End.one_apply]
  have key : ∀ X : Module.End F (Fin (m + 1) → F),
      (Z : Module.End F (Fin (m + 1) → F)) * X *
          ((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F)) ∈
        (compositionChain hϖ D).order ↔ X ∈ (compositionChain hϖ C).order := by
    intro X
    rw [LatticeChain.mem_order, LatticeChain.mem_order]
    constructor
    · intro hX i v hv
      have h1 := hX (i + t) _ ((hZ i v).mpr hv)
      rw [Module.End.mul_apply, Module.End.mul_apply, hZZ] at h1
      exact (hZ i (X v)).mp h1
    · intro hX j w hw
      have h1 : ((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) :
          Module.End F (Fin (m + 1) → F)) w ∈ (compositionChain hϖ C).lattice (j - t) := by
        apply (hZ (j - t) _).mp
        rw [sub_add_cancel, hZZ']
        exact hw
      have h2 := (hZ (j - t) _).mpr (hX _ _ h1)
      rw [sub_add_cancel] at h2
      rw [Module.End.mul_apply, Module.End.mul_apply]
      exact h2
  have hinv : (Z * G * Z⁻¹)⁻¹ = Z * G⁻¹ * Z⁻¹ := by group
  rw [LatticeChain.mem_unitFiltration_zero, LatticeChain.mem_unitFiltration_zero, hinv,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, key, key]

/-- Conjugation by `ζ^{C.startN i}` carries the parahoric subgroup of `C` onto that of its
rotation by `i` blocks. -/
theorem iwahoriRotation_pow_conj_mem_J0_rotateShape_iff (C : BlockShape (m + 1)) {i : ℕ}
    (hi : i ≤ C.length) (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hϖ m ^ C.startN i * g * (iwahoriRotation hϖ m ^ C.startN i)⁻¹ ∈
        J0 F (blkOf (rotateShape C i)) ↔
      g ∈ J0 F (blkOf C) :=
  iwahoriRotation_pow_conj_mem_J0_iff_of_jump hϖ (C := C) (D := rotateShape C i)
    (C.startN_le i) rfl
    (compositionJump_rotateShape C hi (C.startN_le i)) g

/-- The rotation of a repeated shape `α^e` by `i` blocks is the repeated shape of the rotation
of `α`. -/
theorem rotateShape_repeatShape {s : ℕ} (α : BlockShape s) (e N : ℕ) (hN : e * s = N) (i : ℕ) :
    rotateShape (repeatShape α e N hN) i = repeatShape (rotateShape α i) e N hN := by
  refine BlockShape.ext_of_size rfl fun j => ?_
  change α.size _ = α.size _
  congr 1
  apply Fin.ext
  show (((j : ℕ) + i) % (e * α.length)) % α.length = (((j : ℕ) % α.length) + i) % α.length
  rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left e rfl), Nat.mod_add_mod]

/-- Waldspurger V 7: let `α` be a block shape of `s` with `e s = m + 1`, let `i` be at most the
number of blocks of `α`, let `β` be `α` read cyclically from block `i`, and let `a` be the number
of coordinates in the first `i` blocks of `α`. The block sizes of `β` are a permutation of those
of `α`, and conjugation by `ζ^a` carries the parahoric subgroup of `α^e` onto that of `β^e`. -/
def RotatedBlockParahoricStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m s e : ℕ) (hN : e * s = m + 1) (α : BlockShape s)
    (i : ℕ), i ≤ α.length →
    (List.ofFn (rotateShape α i).size).Perm (List.ofFn α.size) ∧
    ∀ g : GL (Fin (m + 1)) F,
      iwahoriRotation hϖ m ^ α.startN i * g * (iwahoriRotation hϖ m ^ α.startN i)⁻¹ ∈
          J0 F (blkOf (repeatShape (rotateShape α i) e (m + 1) hN)) ↔
        g ∈ J0 F (blkOf (repeatShape α e (m + 1) hN))

/-- The rotated repeated shape is the rotation of the repeated shape, whose block `i` starts at
coordinate `α.startN i`; the shifted jumps then give the conjugation. -/
theorem rotatedBlockParahoric : RotatedBlockParahoricStatement.{u} := by
  intro F _ _ _ _ ϖ hϖ m s e hN α i hi
  refine ⟨rotateShape_size_perm α i, fun g => ?_⟩
  have he : 0 < e := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have hstart : (repeatShape α e (m + 1) hN).startN i = α.startN i := by
    have h := startN_repeatShape α e (m + 1) hN he hi
    simpa only [Nat.zero_mul, Nat.zero_add] using h
  have hi' : i ≤ (repeatShape α e (m + 1) hN).length := by
    rw [repeatShape_length]
    exact hi.trans (Nat.le_mul_of_pos_left _ he)
  rw [← rotateShape_repeatShape, ← hstart]
  exact iwahoriRotation_pow_conj_mem_J0_rotateShape_iff hϖ _ hi' g

end Langlands.BaseChange
