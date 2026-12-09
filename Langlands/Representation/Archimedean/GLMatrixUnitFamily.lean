import Langlands.MathlibBase

/-!
# Families of operators with the commutation relations of the matrix units of `𝔤𝔩_n`

A family `e : Fin n → Fin n → End(V)` satisfying the commutation relations of the matrix units
of `𝔤𝔩_n` (`IsGLFamily e`), that is a representation of `𝔤𝔩_n(ℂ)` given on the matrix units, has
weight spaces `wt e ν`, and for a block `A ⊆ Fin n` a block Casimir operator
`blockCasimir A e = ∑_{i ∼ j} e_{ij} e_{ji}` (`i ∼ j`: same block) commuting with the block
operators. This file defines the block highest weight vectors `hwSpace A e ν`, the lowering
closure `lowerSpan` and the block isotypic subspaces `blockIsotypic A e ν`, the subspace generated
by `hwSpace A e ν` under the lowering operators. If the `𝔤𝔩_n` family is also unitary
(`IsUnitaryFamily e`, meaning `e_{ij}^* = e_{ji}`), block isotypic subspaces of distinct weights
are orthogonal (`inner_eq_zero_of_mem_blockIsotypic`).
-/

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset

/-! ## Double sums over `Fin n × Fin n` -/

section Sums

variable {n : ℕ} {M : Type*} [AddCommMonoid M]

/-- A double sum split into the pairs `i < j` (paired with `j, i`) and the diagonal. -/
theorem sum_sum_eq_sum_lt_add_diag (f : Fin n → Fin n → M) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, (if i < j then f i j + f j i else 0) + ∑ i, f i i := by
  have h : ∀ i j, f i j = (if i < j then f i j else 0) + (if i = j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f j i else 0) :=
    sum_comm
  calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if i = j then f i j else 0) +
        (if j < i then f i j else 0)) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
    _ = ∑ i, ∑ j, (if i < j then f i j + f j i else 0) + ∑ i, f i i := by
      simp only [sum_add_distrib, h2, sum_ite_eq, mem_univ, ite_true]
      rw [add_right_comm, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp

end Sums

/-! ## Matrix-unit families -/

section GLFamily

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `e` satisfies the commutation relations of the matrix units `E_{ij}` of `𝔤𝔩_n`:
`e_{ij} e_{kl} = e_{kl} e_{ij} + δ_{jk} e_{il} - δ_{li} e_{kj}`. -/
def IsGLFamily (e : Fin n → Fin n → Module.End ℂ V) : Prop :=
  ∀ i j k l, e i j * e k l =
    e k l * e i j + ((if j = k then e i l else 0) - if l = i then e k j else 0)

/-- The weight space of `ν : Fin n → ℤ`: the vectors on which each `e_{ii}` acts by `ν_i`. -/
def wt (e : Fin n → Fin n → Module.End ℂ V) (ν : Fin n → ℤ) : Submodule ℂ V where
  carrier := {v | ∀ i, e i i v = (ν i : ℂ) • v}
  add_mem' {u v} hu hv i := by
    simp only [Set.mem_ofPred_eq] at hu hv
    rw [map_add, hu i, hv i, smul_add]
  zero_mem' i := by simp
  smul_mem' c v hv i := by
    simp only [Set.mem_ofPred_eq] at hv
    rw [map_smul, hv i, smul_comm]

theorem mem_wt {e : Fin n → Fin n → Module.End ℂ V} {ν : Fin n → ℤ} {v : V} :
    v ∈ wt e ν ↔ ∀ i, e i i v = (ν i : ℂ) • v := Iff.rfl

/-- The root `e_i - e_j`. -/
def rootVec (i j : Fin n) : Fin n → ℤ := Pi.single i 1 - Pi.single j 1

/-- The depth `∑ k ν_k` of a weight; lowering operators increase it. -/
def weightDepth (ν : Fin n → ℤ) : ℤ := ∑ k : Fin n, ((k : ℕ) : ℤ) * ν k

theorem weightDepth_add (ν ν' : Fin n → ℤ) :
    weightDepth (ν + ν') = weightDepth ν + weightDepth ν' := by
  simp only [weightDepth, Pi.add_apply, mul_add, sum_add_distrib]

theorem weightDepth_rootVec (i j : Fin n) :
    weightDepth (rootVec i j) = ((i : ℕ) : ℤ) - (j : ℕ) := by
  simp only [weightDepth, rootVec, Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.single_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- The block relation: `i` and `j` lie both in `A` or both outside `A`. -/
def SameBlock (A : Finset (Fin n)) (i j : Fin n) : Prop := (i ∈ A ↔ j ∈ A)

instance (A : Finset (Fin n)) : DecidableRel (SameBlock A) := fun i j => by
  unfold SameBlock; infer_instance

theorem SameBlock.refl (A : Finset (Fin n)) (i : Fin n) : SameBlock A i i := Iff.rfl

theorem SameBlock.symm {A : Finset (Fin n)} {i j : Fin n} (h : SameBlock A i j) :
    SameBlock A j i := Iff.symm h

theorem SameBlock.trans {A : Finset (Fin n)} {i j k : Fin n} (h : SameBlock A i j)
    (h' : SameBlock A j k) : SameBlock A i k := Iff.trans h h'

theorem sameBlock_univ (i j : Fin n) : SameBlock univ i j := by simp [SameBlock]

/-- The Casimir element `∑_{i ∼ j} e_{ij} e_{ji}` of the block subalgebra `𝔤𝔩_A × 𝔤𝔩_{Aᶜ}`. -/
def blockCasimir (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, if SameBlock A i j then e i j * e j i else 0

/-- The trace `∑_{a ∈ A} e_{aa}` of the block `A`. -/
def blockTrace (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V :=
  ∑ a ∈ A, e a a

namespace IsGLFamily

variable {e : Fin n → Fin n → Module.End ℂ V} (he : IsGLFamily e)
include he

theorem apply_apply (i j k l : Fin n) (v : V) :
    e i j (e k l v) = e k l (e i j v) +
      ((if j = k then e i l v else 0) - if l = i then e k j v else 0) := by
  have := congrArg (fun T => T v) (he i j k l)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply] at this
  rw [this]
  split_ifs <;> simp

theorem apply_mem_wt {ν : Fin n → ℤ} {v : V} (hv : v ∈ wt e ν) (i j : Fin n) :
    e i j v ∈ wt e (ν + rootVec i j) := by
  intro k
  rw [he.apply_apply k k i j, hv k, map_smul]
  simp only [rootVec, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  by_cases hki : k = i <;> by_cases hjk : j = k
  · subst hki; subst hjk; simp
  · subst hki
    simp [hjk, Ne.symm hjk, add_smul]
  · subst hjk
    simp [hki]
    module
  · simp [hki, hjk, Ne.symm hjk]

/-- The weight `ν` of the image is `ν + e_i - e_j`. -/
theorem map_wt_le (ν : Fin n → ℤ) (i j : Fin n) :
    (wt e ν).map (e i j) ≤ wt e (ν + rootVec i j) := by
  rintro _ ⟨v, hv, rfl⟩
  exact he.apply_mem_wt hv i j

theorem commute_blockCasimir (A : Finset (Fin n)) {k l : Fin n} (hkl : SameBlock A k l) :
    Commute (e k l) (blockCasimir A e) := by
  have key : ∀ i j, e k l * (e i j * e j i) = e i j * e j i * e k l +
      (((if l = i then e k j * e j i else 0) - (if j = k then e i l * e j i else 0)) +
        ((if l = j then e i j * e k i else 0) - (if i = k then e i j * e j l else 0))) := by
    intro i j
    rw [← mul_assoc, he k l i j, add_mul, mul_assoc, he k l j i, mul_add, ← mul_assoc]
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero]
    abel
  unfold Commute SemiconjBy blockCasimir
  rw [mul_sum, sum_mul]
  simp only [mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, key]
  have hsplit : ∀ i j, (if SameBlock A i j then e i j * e j i * e k l +
      (((if l = i then e k j * e j i else 0) - (if j = k then e i l * e j i else 0)) +
        ((if l = j then e i j * e k i else 0) - (if i = k then e i j * e j l else 0))) else 0) =
      (if SameBlock A i j then e i j * e j i * e k l else 0) +
      (((if SameBlock A i j ∧ l = i then e k j * e j i else 0) -
        (if SameBlock A i j ∧ j = k then e i l * e j i else 0)) +
        ((if SameBlock A i j ∧ l = j then e i j * e k i else 0) -
          (if SameBlock A i j ∧ i = k then e i j * e j l else 0))) := by
    intro i j
    by_cases h : SameBlock A i j <;> simp [h]
  simp only [hsplit, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ i, ∑ j, (if SameBlock A i j ∧ l = i then e k j * e j i else 0) =
      ∑ j, if SameBlock A l j then e k j * e j l else 0 := by
    rw [Fintype.sum_eq_single l fun i hi => sum_eq_zero fun j _ => by simp [Ne.symm hi]]
    simp
  have e2 : ∑ i, ∑ j, (if SameBlock A i j ∧ j = k then e i l * e j i else 0) =
      ∑ i, if SameBlock A i k then e i l * e k i else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single k fun j hj => by simp [hj]]
    simp
  have e3 : ∑ i, ∑ j, (if SameBlock A i j ∧ l = j then e i j * e k i else 0) =
      ∑ i, if SameBlock A i l then e i l * e k i else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single l fun j hj => by simp [Ne.symm hj]]
    simp
  have e4 : ∑ i, ∑ j, (if SameBlock A i j ∧ i = k then e i j * e j l else 0) =
      ∑ j, if SameBlock A k j then e k j * e j l else 0 := by
    rw [Fintype.sum_eq_single k fun i hi => sum_eq_zero fun j _ => by simp [hi]]
    simp
  rw [e1, e2, e3, e4]
  have h13 : ∑ i, (if SameBlock A i l then e i l * e k i else 0) =
      ∑ i, if SameBlock A i k then e i l * e k i else 0 :=
    sum_congr rfl fun i _ =>
      if_congr ⟨fun h => h.trans hkl.symm, fun h => h.trans hkl⟩ rfl rfl
  have h24 : ∑ j, (if SameBlock A l j then e k j * e j l else 0) =
      ∑ j, if SameBlock A k j then e k j * e j l else 0 :=
    sum_congr rfl fun j _ =>
      if_congr ⟨fun h => hkl.trans h, fun h => hkl.symm.trans h⟩ rfl rfl
  rw [h13, h24]
  simp

theorem commute_blockTrace (A : Finset (Fin n)) {k l : Fin n} (hkl : SameBlock A k l) :
    Commute (e k l) (blockTrace A e) := by
  unfold Commute SemiconjBy blockTrace
  rw [mul_sum, sum_mul, ← sub_eq_zero, ← sum_sub_distrib]
  simp only [he k l, add_sub_cancel_left]
  rw [sum_sub_distrib]
  by_cases hk : k ∈ A
  · have hl : l ∈ A := hkl.mp hk
    simp [sum_ite_eq, sum_ite_eq', hk, hl]
  · have hl : l ∉ A := fun h => hk (hkl.mpr h)
    simp [sum_ite_eq, sum_ite_eq', hk, hl]

/-- The block Casimir on a weight vector: the diagonal and positive-root terms, plus twice the
sum of `e_{ji} e_{ij}` over the positive roots `i < j` of the blocks. -/
theorem blockCasimir_apply_of_mem_wt (A : Finset (Fin n)) {ν : Fin n → ℤ} {v : V}
    (hv : v ∈ wt e ν) :
    blockCasimir A e v =
      (∑ i, (ν i : ℂ) ^ 2 + ∑ i, ∑ j, (if SameBlock A i j ∧ i < j then (ν i : ℂ) - ν j else 0)) • v
        + (2 : ℂ) • ∑ i, ∑ j, (if SameBlock A i j ∧ i < j then e j i (e i j v) else 0) := by
  simp only [blockCasimir, LinearMap.sum_apply]
  have h1 : ∀ i j, (if SameBlock A i j then e i j * e j i else 0) v =
      if SameBlock A i j then e i j (e j i v) else 0 := by
    intro i j; split_ifs <;> simp
  simp only [h1]
  rw [sum_sum_eq_sum_lt_add_diag]
  have hdiag : ∑ i, (if SameBlock A i i then e i i (e i i v) else 0) = (∑ i, (ν i : ℂ) ^ 2) • v := by
    rw [sum_smul]
    refine sum_congr rfl fun i _ => ?_
    simp only [SameBlock.refl, ↓reduceIte]
    rw [hv i, map_smul, hv i, smul_smul, sq]
  have hoff : ∀ i j, (if i < j then (if SameBlock A i j then e i j (e j i v) else 0) +
      (if SameBlock A j i then e j i (e i j v) else 0) else 0) =
      (if SameBlock A i j ∧ i < j then (ν i : ℂ) - ν j else 0) • v +
        (2 : ℂ) • (if SameBlock A i j ∧ i < j then e j i (e i j v) else 0) := by
    intro i j
    by_cases hij : i < j
    · by_cases hs : SameBlock A i j
      · have hji : SameBlock A j i := hs.symm
        simp only [hij, hs, hji, and_self, ↓reduceIte]
        rw [he.apply_apply i j j i]
        simp only [↓reduceIte, hv i, hv j, sub_smul, two_smul]
        abel
      · have hji : ¬SameBlock A j i := fun h => hs h.symm
        simp [hij, hs, hji]
    · simp [hij]
  simp only [hoff, sum_add_distrib, ← sum_smul, ← smul_sum, hdiag, add_smul]
  abel

end IsGLFamily

/-! ## Highest weight vectors and lowering closures -/

/-- The highest weight vectors of weight `ν` for the block subalgebra: vectors of weight `ν`
killed by the raising operators `e_{ij}`, `i < j` in the same block. -/
def hwSpace (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (ν : Fin n → ℤ) :
    Submodule ℂ V :=
  wt e ν ⊓ ⨅ (i : Fin n) (j : Fin n) (_ : SameBlock A i j ∧ i < j), LinearMap.ker (e i j)

theorem mem_hwSpace {A : Finset (Fin n)} {e : Fin n → Fin n → Module.End ℂ V} {ν : Fin n → ℤ}
    {v : V} : v ∈ hwSpace A e ν ↔ v ∈ wt e ν ∧ ∀ i j, SameBlock A i j → i < j → e i j v = 0 := by
  simp only [hwSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact and_congr Iff.rfl ⟨fun h i j hs hij => h i j ⟨hs, hij⟩, fun h i j hij => h i j hij.1 hij.2⟩

/-- The span of the images of `W` under words of length at most `k` in the lowering operators
`e_{ij}` with `j < i` in the same block. -/
def lowerIter (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (W : Submodule ℂ V) :
    ℕ → Submodule ℂ V
  | 0 => W
  | k + 1 => lowerIter A e W k ⊔
      ⨆ (i : Fin n) (j : Fin n) (_ : SameBlock A i j ∧ j < i), (lowerIter A e W k).map (e i j)

/-- The span of the images of `W` under all words in the lowering operators. -/
def lowerSpan (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (W : Submodule ℂ V) :
    Submodule ℂ V :=
  ⨆ k, lowerIter A e W k

section Lowering

variable {A : Finset (Fin n)} {e : Fin n → Fin n → Module.End ℂ V} {W : Submodule ℂ V}

theorem lowerIter_le_succ (k : ℕ) : lowerIter A e W k ≤ lowerIter A e W (k + 1) :=
  le_sup_left

theorem lowerIter_mono : Monotone (lowerIter A e W) :=
  monotone_nat_of_le_succ lowerIter_le_succ

theorem apply_mem_lowerIter_succ {k : ℕ} {x : V} (hx : x ∈ lowerIter A e W k) {i j : Fin n}
    (hs : SameBlock A i j) (hij : j < i) : e i j x ∈ lowerIter A e W (k + 1) := by
  refine (le_sup_right : _ ≤ lowerIter A e W (k + 1)) ?_
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j
    (Submodule.mem_iSup_of_mem ⟨hs, hij⟩ ⟨x, hx, rfl⟩))

theorem mem_lowerSpan_iff {x : V} : x ∈ lowerSpan A e W ↔ ∃ k, x ∈ lowerIter A e W k :=
  Submodule.mem_iSup_of_directed _ lowerIter_mono.directed_le

theorem le_lowerSpan : W ≤ lowerSpan A e W := fun _ hx => mem_lowerSpan_iff.mpr ⟨0, hx⟩

theorem apply_mem_lowerSpan_of_lt {x : V} (hx : x ∈ lowerSpan A e W) {i j : Fin n}
    (hs : SameBlock A i j) (hij : j < i) : e i j x ∈ lowerSpan A e W := by
  obtain ⟨k, hk⟩ := mem_lowerSpan_iff.mp hx
  exact mem_lowerSpan_iff.mpr ⟨k + 1, apply_mem_lowerIter_succ hk hs hij⟩

/-- The lowering closure is contained in every lowering-stable subspace containing `W`. -/
theorem lowerSpan_le {U : Submodule ℂ V} (hWU : W ≤ U)
    (hU : ∀ i j, SameBlock A i j → j < i → ∀ x ∈ U, e i j x ∈ U) : lowerSpan A e W ≤ U := by
  refine iSup_le fun k => ?_
  induction k with
  | zero => exact hWU
  | succ k ih =>
    refine sup_le ih (iSup_le fun i => iSup_le fun j => iSup_le fun h => ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hU i j h.1 h.2 x (ih hx)

variable (he : IsGLFamily e)
include he

/-- **Raising stability.** If `W` is stable under the raising and diagonal operators of the
blocks, so is every step of its lowering closure. -/
theorem apply_mem_lowerIter (hW : ∀ i j, SameBlock A i j → i ≤ j → ∀ x ∈ W, e i j x ∈ W)
    (k : ℕ) : ∀ i j, SameBlock A i j → i ≤ j → ∀ x ∈ lowerIter A e W k,
      e i j x ∈ lowerIter A e W k := by
  induction k with
  | zero => exact hW
  | succ k ih =>
    have hany : ∀ a b, SameBlock A a b → ∀ x ∈ lowerIter A e W k,
        e a b x ∈ lowerIter A e W (k + 1) := by
      intro a b hab x hx
      rcases le_or_gt a b with h | h
      · exact lowerIter_le_succ k (ih a b hab h x hx)
      · exact apply_mem_lowerIter_succ hx hab h
    intro i j hij hle x hx
    have hx' : x ∈ lowerIter A e W k ⊔
        ⨆ (a : Fin n) (b : Fin n) (_ : SameBlock A a b ∧ b < a), (lowerIter A e W k).map (e a b) :=
      hx
    refine (show lowerIter A e W k ⊔ ⨆ (a : Fin n) (b : Fin n) (_ : SameBlock A a b ∧ b < a),
        (lowerIter A e W k).map (e a b) ≤ (lowerIter A e W (k + 1)).comap (e i j) from
      sup_le (fun y hy => lowerIter_le_succ k (ih i j hij hle y hy))
        (iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_)) hx'
    rintro _ ⟨y, hy, rfl⟩
    show e i j (e a b y) ∈ lowerIter A e W (k + 1)
    rw [he.apply_apply i j a b]
    refine add_mem (apply_mem_lowerIter_succ (ih i j hij hle y hy) hab.1 hab.2) (sub_mem ?_ ?_)
    · split_ifs with h
      · subst h
        exact hany i b (hij.trans hab.1) y hy
      · exact zero_mem _
    · split_ifs with h
      · subst h
        exact hany a j (hab.1.trans hij) y hy
      · exact zero_mem _

/-- The lowering closure of a subspace stable under the raising and diagonal operators is stable
under all operators of the blocks. -/
theorem apply_mem_lowerSpan (hW : ∀ i j, SameBlock A i j → i ≤ j → ∀ x ∈ W, e i j x ∈ W)
    {x : V} (hx : x ∈ lowerSpan A e W) {i j : Fin n} (hs : SameBlock A i j) :
    e i j x ∈ lowerSpan A e W := by
  rcases le_or_gt i j with h | h
  · obtain ⟨k, hk⟩ := mem_lowerSpan_iff.mp hx
    exact mem_lowerSpan_iff.mpr ⟨k, apply_mem_lowerIter he hW k i j hs h x hk⟩
  · exact apply_mem_lowerSpan_of_lt hx hs h

omit he in
theorem hwSpace_stable (ν : Fin n → ℤ) :
    ∀ i j, SameBlock A i j → i ≤ j → ∀ x ∈ hwSpace A e ν, e i j x ∈ hwSpace A e ν := by
  intro i j hs hij x hx
  rw [mem_hwSpace] at hx
  rcases hij.lt_or_eq with h | rfl
  · rw [hx.2 i j hs h]
    exact zero_mem _
  · rw [hx.1 i]
    exact Submodule.smul_mem _ _ (by rw [mem_hwSpace]; exact hx)

/-- The weights at most `ν`: the span of the weight spaces of `ν` and of the weights of larger
depth. -/
def wtLE (e : Fin n → Fin n → Module.End ℂ V) (ν : Fin n → ℤ) : Submodule ℂ V :=
  ⨆ (ν' : Fin n → ℤ) (_ : ν' = ν ∨ weightDepth ν < weightDepth ν'), wt e ν'

omit he in
theorem wt_le_wtLE (ν : Fin n → ℤ) : wt e ν ≤ wtLE e ν :=
  le_iSup₂_of_le ν (Or.inl rfl) le_rfl

theorem apply_mem_wtLE {ν : Fin n → ℤ} {x : V} (hx : x ∈ wtLE e ν) {i j : Fin n} (hij : j < i) :
    e i j x ∈ wtLE e ν := by
  refine (show wtLE e ν ≤ (wtLE e ν).comap (e i j) from
    iSup₂_le fun ν' hν' => ?_) hx
  rw [← Submodule.map_le_iff_le_comap]
  refine (he.map_wt_le ν' i j).trans (le_iSup₂_of_le (ν' + rootVec i j) (Or.inr ?_) le_rfl)
  have hd : weightDepth (ν' + rootVec i j) = weightDepth ν' + (((i : ℕ) : ℤ) - (j : ℕ)) := by
    rw [weightDepth_add, weightDepth_rootVec]
  have hij' : ((j : ℕ) : ℤ) < (i : ℕ) := by exact_mod_cast hij
  rcases hν' with rfl | h
  · omega
  · omega

/-- The lowering closure of a space of weight vectors of weight `ν` has weights at most `ν`. -/
theorem lowerSpan_le_wtLE {ν : Fin n → ℤ} (hW : W ≤ wt e ν) : lowerSpan A e W ≤ wtLE e ν :=
  lowerSpan_le (hW.trans (wt_le_wtLE ν)) fun _ _ _ hij _ hx => apply_mem_wtLE he hx hij

end Lowering

/-- The subspace generated by the block highest weight vectors of weight `ν`. -/
def blockIsotypic (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (ν : Fin n → ℤ) :
    Submodule ℂ V :=
  lowerSpan A e (hwSpace A e ν)

end GLFamily

/-! ## Unitary families -/

section Unitary

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped InnerProductSpace

/-- The adjoint of `e_{ij}` is `e_{ji}`. -/
def IsUnitaryFamily (e : Fin n → Fin n → Module.End ℂ V) : Prop :=
  ∀ i j u w, ⟪e i j u, w⟫_ℂ = ⟪u, e j i w⟫_ℂ

variable {e : Fin n → Fin n → Module.End ℂ V}

theorem IsUnitaryFamily.inner_eq_zero_of_mem_wt (hu : IsUnitaryFamily e) {ν ν' : Fin n → ℤ}
    (hνν' : ν ≠ ν') {u w : V} (hu' : u ∈ wt e ν) (hw : w ∈ wt e ν') : ⟪u, w⟫_ℂ = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hνν'
  have h := hu i i u w
  rw [hu' i, hw i, inner_smul_left, inner_smul_right, map_intCast] at h
  have hne : ((ν i : ℂ) - ν' i) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hi
  have : ((ν i : ℂ) - ν' i) * ⟪u, w⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp this).resolve_left hne

variable {A : Finset (Fin n)}

theorem inner_eq_zero_of_mem_hwSpace_of_mem_blockIsotypic (he : IsGLFamily e)
    (hu : IsUnitaryFamily e) {ν ν' : Fin n → ℤ} (hνν' : ν ≠ ν')
    (hd : weightDepth ν ≤ weightDepth ν') {u x : V} (hu' : u ∈ hwSpace A e ν)
    (hx : x ∈ blockIsotypic A e ν') : ⟪u, x⟫_ℂ = 0 := by
  have hle : wtLE e ν' ≤ LinearMap.ker (innerₛₗ ℂ u) := by
    refine iSup₂_le fun ν'' hν'' w hw => ?_
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply]
    refine hu.inner_eq_zero_of_mem_wt ?_ (mem_hwSpace.mp hu').1 hw
    rintro rfl
    rcases hν'' with h | h
    · exact hνν' h
    · omega
  have := hle (lowerSpan_le_wtLE he (inf_le_left : hwSpace A e ν' ≤ wt e ν') hx)
  simpa using this

/-- **Orthogonality of block isotypic subspaces** for distinct highest weights. -/
theorem inner_eq_zero_of_mem_blockIsotypic (he : IsGLFamily e) (hu : IsUnitaryFamily e)
    {ν ν' : Fin n → ℤ} (hνν' : ν ≠ ν') {x x' : V} (hx : x ∈ blockIsotypic A e ν)
    (hx' : x' ∈ blockIsotypic A e ν') : ⟪x, x'⟫_ℂ = 0 := by
  -- reduce to the case `weightDepth ν ≤ weightDepth ν'`
  suffices H : ∀ ν ν' : Fin n → ℤ, ν ≠ ν' → weightDepth ν ≤ weightDepth ν' →
      ∀ x ∈ blockIsotypic A e ν, ∀ x' ∈ blockIsotypic A e ν', ⟪x, x'⟫_ℂ = 0 by
    rcases le_total (weightDepth ν) (weightDepth ν') with h | h
    · exact H ν ν' hνν' h x hx x' hx'
    · rw [← inner_conj_symm, H ν' ν (Ne.symm hνν') h x' hx' x hx, map_zero]
  intro ν ν' hνν' hd x hx x' hx'
  let U : Submodule ℂ V := (blockIsotypic A e ν')ᗮ
  have hle : blockIsotypic A e ν ≤ U := by
    refine lowerSpan_le (fun u hu' => ?_) fun i j hs hij y hy => ?_
    · rw [Submodule.mem_orthogonal']
      intro w hw
      exact inner_eq_zero_of_mem_hwSpace_of_mem_blockIsotypic he hu hνν' hd hu' hw
    · rw [Submodule.mem_orthogonal'] at hy ⊢
      intro w hw
      rw [hu i j]
      exact hy _ (apply_mem_lowerSpan he (hwSpace_stable ν') hw hs.symm)
  have := hle hx
  rw [Submodule.mem_orthogonal'] at this
  exact this x' hx'

end Unitary

end Langlands.Archimedean
