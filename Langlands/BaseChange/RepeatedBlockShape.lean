import Langlands.BaseChange.CompositionParahoric
import Langlands.Representation.Classification.MaximalConePolygon

/-! # Repeated block shapes

Waldspurger's shape `α^e` (I 9): the ordered block shape `α` of `s` repeated `e` times, a block
shape of `e s`. Its block index is computed from that of `α`, and it is periodic under
translation by `s` coordinates, so `ζ^s` normalizes its parahoric subgroup (IV 1). -/

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

namespace RepeatedBlockShape

theorem length_pos_of_lt {e l k : ℕ} (h : k < e * l) : 0 < l :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

theorem lt_mul_of_lt {e l q r : ℕ} (hq : q < e) (hr : r < l) : q * l + r < e * l :=
  calc q * l + r < q * l + l := by omega
    _ = (q + 1) * l := (add_one_mul q l).symm
    _ ≤ e * l := Nat.mul_le_mul_right _ hq

theorem startN_zero {n : ℕ} (B : BlockShape n) : B.startN 0 = 0 := by
  unfold BlockShape.startN
  rw [Finset.filter_false_of_mem (fun k _ => Nat.not_lt_zero _), Finset.sum_empty]

end RepeatedBlockShape

open RepeatedBlockShape

variable {s : ℕ}

/-- Waldspurger's shape `α^e` (I 9): the blocks of `α`, a block shape of `s`, repeated `e`
times in order, as a block shape of `N = e s`. -/
def repeatShape (α : BlockShape s) (e N : ℕ) (hN : e * s = N) : BlockShape N where
  length := e * α.length
  size i := α.size ⟨i % α.length, Nat.mod_lt _ (length_pos_of_lt i.isLt)⟩
  positive i := α.positive _
  sum_eq := by
    rw [← hN, ← Fintype.sum_equiv finProdFinEquiv (fun x => α.size x.2) _ ?_]
    · rw [Fintype.sum_prod_type]
      simp only [α.sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro x
      congr 1
      apply Fin.ext
      simp only [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt x.2.isLt]

variable (α : BlockShape s) (e N : ℕ) (hN : e * s = N)

@[simp] theorem repeatShape_length : (repeatShape α e N hN).length = e * α.length := rfl

theorem size_repeatShape (q : ℕ) (r : Fin α.length) (h : q * α.length + r < e * α.length) :
    (repeatShape α e N hN).size ⟨q * α.length + r, h⟩ = α.size r := by
  change α.size _ = α.size r
  congr 1
  apply Fin.ext
  change (q * α.length + r) % α.length = r
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-- Within copy number `q` of `α`, the start of block `r` of `α^e` is `q s` plus the start of
block `r` of `α`. -/
theorem startN_repeatShape_add {q : ℕ} (hq : q < e)
    (h0 : (repeatShape α e N hN).startN (q * α.length) = q * s) {r : ℕ} (hr : r ≤ α.length) :
    (repeatShape α e N hN).startN (q * α.length + r) = q * s + α.startN r := by
  induction r with
  | zero => rw [Nat.add_zero, h0, startN_zero, Nat.add_zero]
  | succ r ih =>
    have hr' : r < α.length := hr
    have hlt : q * α.length + r < (repeatShape α e N hN).length := lt_mul_of_lt hq hr'
    have h1 := (repeatShape α e N hN).startN_succ ⟨q * α.length + r, hlt⟩
    have h2 := α.startN_succ ⟨r, hr'⟩
    simp only at h1 h2
    rw [← Nat.add_assoc, h1, ih hr'.le, size_repeatShape α e N hN q ⟨r, hr'⟩ hlt, h2,
      Nat.add_assoc]

theorem startN_repeatShape_mul {q : ℕ} (hq : q ≤ e) :
    (repeatShape α e N hN).startN (q * α.length) = q * s := by
  induction q with
  | zero => rw [Nat.zero_mul, startN_zero, Nat.zero_mul]
  | succ q ih =>
    have hq' : q < e := hq
    rw [add_one_mul, startN_repeatShape_add α e N hN hq' (ih hq'.le) le_rfl,
      α.startN_of_length_le le_rfl, add_one_mul]

theorem startN_repeatShape {q r : ℕ} (hq : q < e) (hr : r ≤ α.length) :
    (repeatShape α e N hN).startN (q * α.length + r) = q * s + α.startN r :=
  startN_repeatShape_add α e N hN hq (startN_repeatShape_mul α e N hN hq.le) hr

/-- The block of coordinate `k` of `α^e`: copy number `k / s` of the block of `α` containing
`k mod s`. -/
theorem blockIndex_repeatShape (hs : 0 < s) (k : Fin N) :
    (blockIndex (repeatShape α e N hN) k : ℕ) =
      (k : ℕ) / s * α.length + blockIndex α ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩ := by
  set q := (k : ℕ) / s with hqdef
  set i' := blockIndex α ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩ with hi'
  obtain ⟨h3, h4⟩ := α.blockIndex_spec ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩
  rw [← hi'] at h3 h4
  have hk : (k : ℕ) = q * s + (k : ℕ) % s := by
    rw [hqdef, Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hqe : q < e := by
    have hkN : (k : ℕ) < e * s := hN ▸ k.isLt
    by_contra hcon
    have : e * s ≤ q * s := Nat.mul_le_mul_right _ (Nat.le_of_not_lt hcon)
    omega
  have hilt : q * α.length + i' < (repeatShape α e N hN).length := lt_mul_of_lt hqe i'.isLt
  have hb := ((repeatShape α e N hN).blockIndex_eq_iff k ⟨q * α.length + i', hilt⟩).2
    ⟨by
      change (repeatShape α e N hN).startN (q * α.length + i') ≤ k
      rw [startN_repeatShape α e N hN hqe i'.isLt.le]
      simp only at h3
      omega,
    by
      change (k : ℕ) < (repeatShape α e N hN).startN (q * α.length + i') +
        (repeatShape α e N hN).size ⟨q * α.length + i', hilt⟩
      rw [startN_repeatShape α e N hN hqe i'.isLt.le, size_repeatShape α e N hN q i' hilt]
      simp only at h4
      omega⟩
  rw [hb]

variable {m : ℕ}

/-- The repeated shape `α^e` of `m + 1 = e s` is periodic under translation by `s` coordinates
and by the number of blocks of `α`. -/
theorem isShiftPeriodic_repeatShape (α : BlockShape s) (e : ℕ) (hN : e * s = m + 1) :
    IsShiftPeriodic (repeatShape α e (m + 1) hN) s α.length := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  refine ⟨fun k h => ?_, fun k h h' => ?_⟩
  · rw [blockIndex_repeatShape α e (m + 1) hN hs, blockIndex_repeatShape α e (m + 1) hN hs]
    have hmod : (blockIndex α ⟨((k : ℕ) + s) % s, Nat.mod_lt _ hs⟩ : ℕ) =
        blockIndex α ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩ :=
      congrArg (fun x : Fin s => (blockIndex α x : ℕ)) (Fin.ext (Nat.add_mod_right _ _))
    simp only
    rw [hmod, Nat.add_div_right _ hs, add_one_mul]
    ring
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => by simp [h0] at hN
    rw [blockIndex_repeatShape α _ (m + 1) hN hs, blockIndex_repeatShape α _ (m + 1) hN hs,
      repeatShape_length]
    simp only
    have hN' : e' * s + s = m + 1 := by rw [← hN, add_one_mul]
    have hk1 : (k : ℕ) + s - (m + 1) < s := by have := k.isLt; omega
    have hk2 : (k : ℕ) = ((k : ℕ) + s - (m + 1)) + s * e' := by
      rw [Nat.mul_comm]; omega
    have hdiv : ((k : ℕ) + s - (m + 1)) / s = 0 := Nat.div_eq_of_lt hk1
    have hdivk : (k : ℕ) / s = e' := by
      rw [hk2, Nat.add_mul_div_left _ _ hs, hdiv, zero_add]
    have hmod : (blockIndex α ⟨((k : ℕ) + s - (m + 1)) % s, Nat.mod_lt _ hs⟩ : ℕ) =
        blockIndex α ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩ := by
      refine congrArg (fun x : Fin s => (blockIndex α x : ℕ)) (Fin.ext ?_)
      change ((k : ℕ) + s - (m + 1)) % s = (k : ℕ) % s
      conv_rhs => rw [hk2]
      rw [Nat.add_mul_mod_self_left]
    rw [hmod, hdiv, hdivk]
    ring

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- Waldspurger IV 1: for `α` a block shape of `s` and `m + 1 = e s`, conjugation by `ζ^s`
preserves the parahoric subgroup `I_{α^e}`. -/
theorem iwahoriRotation_pow_conj_mem_J0_repeatShape_iff (α : BlockShape s) (e : ℕ)
    (hN : e * s = m + 1) (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hϖ m ^ s * g * (iwahoriRotation hϖ m ^ s)⁻¹ ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) ↔
      g ∈ J0 F (blkOf (repeatShape α e (m + 1) hN)) := by
  have hs : s ≤ m + 1 := by
    rw [← hN]
    exact Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN)
  exact iwahoriRotation_pow_conj_mem_J0_iff hϖ _ hs (isShiftPeriodic_repeatShape α e hN) g

/-- Waldspurger's repeated shape `α^e` (I 9) and the normalization of its parahoric subgroup by
`ζ^s` (IV 1): for a block shape `α` of `s` and `e s = m + 1`, (1) the coordinate `k` of `α^e`
lies in block `⌊k / s⌋ t + i`, where `t` is the number of blocks of `α` and `i` is the block of
`α` containing `k mod s`; (2) `α^e` is periodic under translation by `s` coordinates and `t`
blocks; (3) conjugation by `ζ^s` preserves `I_{α^e} = J0 K (blkOf α^e)`. -/
def RepeatedBlockShapeStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K]) (hπ : Irreducible π) (m s e : ℕ) (α : BlockShape s) (hN : e * s = m + 1),
    (∀ (hs : 0 < s) (k : Fin (m + 1)),
      (blockIndex (repeatShape α e (m + 1) hN) k : ℕ) =
        (k : ℕ) / s * α.length + blockIndex α ⟨(k : ℕ) % s, Nat.mod_lt _ hs⟩) ∧
    IsShiftPeriodic (repeatShape α e (m + 1) hN) s α.length ∧
    ∀ g : GL (Fin (m + 1)) K,
      iwahoriRotation hπ m ^ s * g * (iwahoriRotation hπ m ^ s)⁻¹ ∈
          J0 K (blkOf (repeatShape α e (m + 1) hN)) ↔
        g ∈ J0 K (blkOf (repeatShape α e (m + 1) hN))

theorem repeatedBlockShape : RepeatedBlockShapeStatement.{u} := by
  intro K _ _ _ _ π hπ m s e α hN
  exact ⟨fun hs k => blockIndex_repeatShape α e (m + 1) hN hs k,
    isShiftPeriodic_repeatShape α e hN,
    fun g => iwahoriRotation_pow_conj_mem_J0_repeatShape_iff hπ α e hN g⟩

end Langlands.BaseChange
