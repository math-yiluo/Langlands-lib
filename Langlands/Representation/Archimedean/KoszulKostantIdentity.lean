import Langlands.Representation.Archimedean.KoszulSlotOperators
import Langlands.Representation.Archimedean.SpecialLinearRegularWeights

/-!
# Kostant's identity for harmonic forms on an abelian nilradical

For a family `e` satisfying the `𝔤𝔩_n` relations and a block `A ⊆ Fin n`, the operator
`kostantOp A e = blockCasimir A e + ∑_{a ∈ A, b ∉ A} (e_{aa} - e_{bb})` splits the Casimir element:
`∑_{ij} e_{ij} e_{ji} = kostantOp A e + 2 ∑_{a ∈ A, b ∉ A} e_{ba} e_{ab}`
(`IsGLFamily.blockCasimir_univ_eq`). This file proves Kostant's identity for forms
(`IsGLFamily.kostantOp_formOp_eq`): if the Casimir element of `e` is the scalar `c`, and `g` is
an alternating function of index pairs supported on `A × Aᶜ` and killed by both the Koszul
differential of that block and the slotwise contraction `∑_{a ∈ A, b ∉ A} e_{ba} g(…, (a, b), …)`,
then `kostantOp A (formOp e) g = c g`. For a unitary family the contraction in the first
slot is a degreewise multiple of the adjoint for the ordered tuple inner products with the
matrix units orthonormal.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset Function

/-! ## The operators -/

section Operators

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `∑_{a ∈ A, b ∉ A} (e_{aa} - e_{bb})`. -/
def crossTrace (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V :=
  ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then e a a - e b b else 0

/-- `∑_{a ∈ A, b ∉ A} e_{ba} e_{ab}`. -/
def crossCasimir (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V :=
  ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then e b a * e a b else 0

/-- The operator `Ω_A + ∑_{a ∈ A, b ∉ A} (e_{aa} - e_{bb})`, where `Ω_A` is the Casimir element of
the block subalgebra `𝔤𝔩_A × 𝔤𝔩_{Aᶜ}`. -/
def kostantOp (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V :=
  blockCasimir A e + crossTrace A e

theorem endo_ite_apply (p : Prop) [Decidable p] (T : Module.End ℂ V) (v : V) :
    (if p then T else 0) v = if p then T v else 0 := by
  split_ifs <;> rfl

theorem blockCasimir_apply (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (v : V) :
    blockCasimir A e v = ∑ i, ∑ j, if SameBlock A i j then e i j (e j i v) else 0 := by
  simp only [blockCasimir, LinearMap.sum_apply, endo_ite_apply, Module.End.mul_apply]

theorem crossTrace_apply (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (v : V) :
    crossTrace A e v = ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then e a a v - e b b v else 0 := by
  simp only [crossTrace, LinearMap.sum_apply, endo_ite_apply, LinearMap.sub_apply]

theorem crossCasimir_apply (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (v : V) :
    crossCasimir A e v = ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then e b a (e a b v) else 0 := by
  simp only [crossCasimir, LinearMap.sum_apply, endo_ite_apply, Module.End.mul_apply]

variable {e : Fin n → Fin n → Module.End ℂ V}

/-- **Splitting of the Casimir element.** `Ω = Ω_A + ∑_{a ∈ A, b ∉ A}(e_{aa} - e_{bb}) +
2 ∑_{a ∈ A, b ∉ A} e_{ba} e_{ab}`. -/
theorem IsGLFamily.blockCasimir_univ_eq (he : IsGLFamily e) (A : Finset (Fin n)) :
    blockCasimir univ e = kostantOp A e + (2 : ℂ) • crossCasimir A e := by
  have key : ∀ i j, e i j * e j i = (if SameBlock A i j then e i j * e j i else 0) +
      (if i ∈ A ∧ j ∉ A then e j i * e i j else 0) +
      (if i ∈ A ∧ j ∉ A then e i i - e j j else 0) +
      (if j ∈ A ∧ i ∉ A then e i j * e j i else 0) := by
    intro i j
    have h := he i j j i
    simp only [↓reduceIte] at h
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [SameBlock, hi, hj]
    · simp only [SameBlock, hi, hj, true_iff, not_false_eq_true, and_self, ↓reduceIte,
        not_true_eq_false, zero_add, add_zero]
      rw [h]
    · simp [SameBlock, hi, hj]
    · simp [SameBlock, hi, hj]
  have h3 : ∑ i, ∑ j, (if j ∈ A ∧ i ∉ A then e i j * e j i else 0) = crossCasimir A e := by
    rw [sum_comm]
    rfl
  have h0 : blockCasimir univ e = ∑ i, ∑ j, e i j * e j i := by
    simp only [blockCasimir, sameBlock_univ, ↓reduceIte]
  rw [h0, show (∑ i, ∑ j, e i j * e j i) = ∑ i, ∑ j, ((if SameBlock A i j then e i j * e j i else 0) +
      (if i ∈ A ∧ j ∉ A then e j i * e i j else 0) +
      (if i ∈ A ∧ j ∉ A then e i i - e j j else 0) +
      (if j ∈ A ∧ i ∉ A then e i j * e j i else 0)) from
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => key i j]
  simp only [sum_add_distrib, h3]
  rw [kostantOp, blockCasimir, crossTrace, two_smul]
  unfold crossCasimir
  abel

theorem IsGLFamily.commute_crossTrace (he : IsGLFamily e) (A : Finset (Fin n)) {k l : Fin n}
    (hkl : SameBlock A k l) : Commute (e k l) (crossTrace A e) := by
  have hc : SameBlock Aᶜ k l := by
    simp only [SameBlock, mem_compl] at hkl ⊢
    exact not_congr hkl
  have hsplit : crossTrace A e = ∑ b, (if b ∉ A then blockTrace A e else 0) -
      ∑ a, (if a ∈ A then blockTrace Aᶜ e else 0) := by
    have h1 : ∀ a b, (if a ∈ A ∧ b ∉ A then e a a - e b b else 0) =
        (if a ∈ A ∧ b ∉ A then e a a else 0) - (if a ∈ A ∧ b ∉ A then e b b else 0) := by
      intro a b
      split_ifs <;> simp
    simp only [crossTrace, h1, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ A
      · simp [hb]
      · simp [hb, blockTrace]
    · refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ A
      · simp only [ha, true_and, ↓reduceIte, blockTrace]
        rw [← sum_filter]
        congr 1
        ext b
        simp
      · simp [ha]
  rw [hsplit]
  refine Commute.sub_right (Commute.sum_right _ _ _ fun b _ => ?_)
    (Commute.sum_right _ _ _ fun a _ => ?_)
  · split_ifs <;> first | exact he.commute_blockTrace A hkl | exact Commute.zero_right _
  · split_ifs <;> first | exact he.commute_blockTrace Aᶜ hc | exact Commute.zero_right _

theorem IsGLFamily.commute_kostantOp (he : IsGLFamily e) (A : Finset (Fin n)) {k l : Fin n}
    (hkl : SameBlock A k l) : Commute (e k l) (kostantOp A e) :=
  (he.commute_blockCasimir A hkl).add_right (he.commute_crossTrace A hkl)

/-- On a weight vector of weight `μ`, `kostantOp A e` acts by `blockValue A μ` plus twice the sum
of the products `e_{ji} e_{ij}` of a lowering and a raising operator of the blocks. -/
theorem IsGLFamily.kostantOp_apply_of_mem_wt (he : IsGLFamily e) (A : Finset (Fin n))
    {μ : Fin n → ℤ} {v : V} (hv : v ∈ wt e μ) :
    kostantOp A e v = (blockValue A μ : ℂ) • v +
      (2 : ℂ) • ∑ i, ∑ j, (if SameBlock A i j ∧ i < j then e j i (e i j v) else 0) := by
  rw [kostantOp, LinearMap.add_apply, he.blockCasimir_apply_of_mem_wt A hv, crossTrace_apply]
  have hcross : ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then e a a v - e b b v else 0) =
      (∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then (μ a : ℂ) - μ b else 0)) • v := by
    rw [sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_smul]
    refine sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [hv a, hv b, sub_smul]
    · simp
  have hval : (blockValue A μ : ℂ) = ∑ i, (μ i : ℂ) ^ 2 +
      ∑ i, ∑ j, (if SameBlock A i j ∧ i < j then (μ i : ℂ) - μ j else 0) +
      ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then (μ a : ℂ) - μ b else 0) := by
    have hp : ∀ i j, (((if BlockPrec A i j then μ i - μ j else 0 : ℤ)) : ℂ) =
        (if SameBlock A i j ∧ i < j then (μ i : ℂ) - μ j else 0) +
          (if i ∈ A ∧ j ∉ A then (μ i : ℂ) - μ j else 0) := by
      intro i j
      simp only [BlockPrec, SameBlock]
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hij : i < j <;> simp [hi, hj, hij]
    rw [blockValue, Int.cast_add]
    simp only [Int.cast_sum, hp, sum_add_distrib, Int.cast_pow]
    abel
  rw [hcross, hval]
  simp only [add_smul]
  abel

end Operators

/-! ## Block support of the operator on forms -/

section Support

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Module ℂ V] in
theorem IsBlockSupported.zero (A : Finset (Fin n)) :
    IsBlockSupported A (0 : (Fin r → Fin n × Fin n) → V) := fun _ _ _ => rfl

theorem IsBlockSupported.kostantOp {A : Finset (Fin n)} {e : Fin n → Fin n → Module.End ℂ V}
    {g : (Fin r → Fin n × Fin n) → V} (hg : IsBlockSupported A g) :
    IsBlockSupported A (kostantOp A (fun i j => Langlands.Archimedean.formOp e i j) g) := by
  intro y m hm
  rw [Langlands.Archimedean.kostantOp, LinearMap.add_apply, Pi.add_apply, blockCasimir_apply,
    crossTrace_apply, Finset.sum_apply, Finset.sum_apply]
  rw [sum_eq_zero fun i _ => ?_, sum_eq_zero fun a _ => ?_, add_zero]
  · rw [Finset.sum_apply]
    refine sum_eq_zero fun b _ => ?_
    split_ifs with h
    · have ha : SameBlock A a a := SameBlock.refl A a
      have hb : SameBlock A b b := SameBlock.refl A b
      rw [Pi.sub_apply, hg.formOp ha y m hm, hg.formOp hb y m hm, sub_zero]
    · rfl
  · rw [Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exact (hg.formOp h.symm).formOp h y m hm
    · rfl

end Support

/-! ## Two arguments acted on by the block subalgebra -/

section Slots

variable {n : ℕ} {X : Type*} [AddCommGroup X]

theorem slotOp_sum {κ : Type*} (s : Finset κ) (i j : Fin n) (φ : κ → Fin n × Fin n → X)
    (β : Fin n × Fin n) :
    slotOp i j (fun α => ∑ m ∈ s, φ m α) β = ∑ m ∈ s, slotOp i j (φ m) β := by
  simp only [slotOp]
  split_ifs <;> simp [sum_sub_distrib]

theorem slotOp_slotOp_diag (i j : Fin n) (φ : Fin n × Fin n → X) {a b : Fin n} (hab : a ≠ b) :
    slotOp i j (slotOp j i φ) (a, b) =
      (if i = b then φ (a, b) else 0) + (if j = a then φ (a, b) else 0) := by
  simp only [slotOp]
  split_ifs <;> subst_vars <;> simp_all

theorem slotOp_slotOp_cross (i j : Fin n) (Φ : Fin n × Fin n → Fin n × Fin n → X)
    {a b a' b' : Fin n} (h1 : b ≠ a') (h2 : a ≠ b') :
    slotOp i j (fun α => slotOp j i (Φ α) (a', b')) (a, b) =
      (if i = b ∧ j = b' then Φ (a, b') (a', b) else 0) +
        (if i = a' ∧ j = a then Φ (a', b) (a, b') else 0) := by
  simp only [slotOp]
  split_ifs <;> subst_vars <;> simp_all

theorem filter_sameBlock_of_mem {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    (univ.filter fun i => SameBlock A i a) = A := by
  ext i
  simp [SameBlock, ha]

theorem filter_sameBlock_of_not_mem {A : Finset (Fin n)} {b : Fin n} (hb : b ∉ A) :
    (univ.filter fun j => SameBlock A b j) = Aᶜ := by
  ext j
  simp only [mem_filter, mem_univ, true_and, SameBlock, hb, false_iff, mem_compl]

/-- The block Casimir acting on one argument of an index pair `(a, b)`, `a ∈ A`, `b ∉ A`, is
multiplication by `n = #A + #Aᶜ`. -/
theorem sum_sameBlock_slotOp_diag (A : Finset (Fin n)) (φ : Fin n × Fin n → X) {β : Fin n × Fin n}
    (hβ : β.1 ∈ A ∧ β.2 ∉ A) :
    ∑ i, ∑ j, (if SameBlock A i j then slotOp i j (slotOp j i φ) β else 0) =
      (#A + #Aᶜ) • φ β := by
  obtain ⟨a, b⟩ := β
  obtain ⟨ha, hb⟩ := hβ
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hpt : ∀ i j, (if SameBlock A i j then slotOp i j (slotOp j i φ) (a, b) else 0) =
      (if i = b then (if SameBlock A b j then φ (a, b) else 0) else 0) +
        (if j = a then (if SameBlock A i a then φ (a, b) else 0) else 0) := by
    intro i j
    rw [slotOp_slotOp_diag i j φ hab]
    by_cases hib : i = b <;> by_cases hja : j = a <;> subst_vars
    · simp [SameBlock, ha, hb]
    · simp [hja]
    · simp [hib]
    · simp [hib, hja]
  simp only [hpt, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, filter_sameBlock_of_not_mem hb,
    filter_sameBlock_of_mem ha, add_smul, add_comm]

/-- The block Casimir acting on two different arguments `(a, b)`, `(a', b')` exchanges their
second indices or their first indices. -/
theorem sum_sameBlock_slotOp_cross (A : Finset (Fin n)) (Φ : Fin n × Fin n → Fin n × Fin n → X)
    {a b a' b' : Fin n} (ha : a ∈ A) (hb : b ∉ A) (ha' : a' ∈ A) (hb' : b' ∉ A) :
    ∑ i, ∑ j, (if SameBlock A i j then slotOp i j (fun α => slotOp j i (Φ α) (a', b')) (a, b)
      else 0) = Φ (a, b') (a', b) + Φ (a', b) (a, b') := by
  have h1 : b ≠ a' := fun h => hb (h ▸ ha')
  have h2 : a ≠ b' := fun h => hb' (h ▸ ha)
  have hpt : ∀ i j, (if SameBlock A i j then slotOp i j (fun α => slotOp j i (Φ α) (a', b')) (a, b)
      else 0) = (if i = b ∧ j = b' then Φ (a, b') (a', b) else 0) +
        (if i = a' ∧ j = a then Φ (a', b) (a, b') else 0) := by
    intro i j
    rw [slotOp_slotOp_cross i j Φ h1 h2]
    by_cases hs : SameBlock A i j
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      have e1 : ¬(i = b ∧ j = b') := by
        rintro ⟨rfl, rfl⟩
        exact hs (by simp [SameBlock, hb, hb'])
      have e2 : ¬(i = a' ∧ j = a) := by
        rintro ⟨rfl, rfl⟩
        exact hs (by simp [SameBlock, ha, ha'])
      simp [e1, e2]
  simp only [hpt, sum_add_distrib, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]

end Slots

/-! ## Alternation -/

section Alt

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Module ℂ V] in
theorem IsAltForm.update_update_swap {g : (Fin r → Fin n × Fin n) → V} (hg : IsAltForm g)
    {m m' : Fin r} (h : m ≠ m') (u v : Fin n × Fin n) (y : Fin r → Fin n × Fin n) :
    g (update (update y m v) m' u) = -g (update (update y m u) m' v) := by
  have hy : update (update y m v) m' u = update (update y m u) m' v ∘ Equiv.swap m m' := by
    funext k
    simp only [comp_apply]
    by_cases hkm : k = m
    · subst hkm
      simp [update_of_ne h, Equiv.swap_apply_left]
    · by_cases hkm' : k = m'
      · subst hkm'
        simp [update_of_ne h, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hkm hkm']
        simp [update_of_ne hkm, update_of_ne hkm']
  rw [hy, hg, Equiv.Perm.sign_swap h]
  simp

end Alt

/-! ## The two-body terms -/

section TwoBody

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem tupleOp_tupleOp_apply (i j k l : Fin n) (g : (Fin r → Fin n × Fin n) → V)
    (y : Fin r → Fin n × Fin n) :
    tupleOp i j (tupleOp k l g) y = ∑ m, ∑ m', slotOp i j
      (fun α => slotOp k l (fun β => g (update (update y m α) m' β)) (update y m α m')) (y m) := by
  rw [tupleOp_apply]
  refine sum_congr rfl fun m _ => ?_
  simp only [tupleOp_apply]
  exact slotOp_sum univ i j _ (y m)

theorem sum_sum_ite_sum {M : Type*} [AddCommMonoid M] {κ : Type*} (s : Finset κ)
    (p : Fin n → Fin n → Prop) [DecidableRel p] (F : Fin n → Fin n → κ → M) :
    ∑ i, ∑ j, (if p i j then ∑ k ∈ s, F i j k else 0) =
      ∑ k ∈ s, ∑ i, ∑ j, (if p i j then F i j k else 0) := by
  have h : ∀ i j, (if p i j then ∑ k ∈ s, F i j k else 0) =
      ∑ k ∈ s, (if p i j then F i j k else 0) := fun i j => by split_ifs <;> simp
  simp only [h]
  calc ∑ i, ∑ j, ∑ k ∈ s, (if p i j then F i j k else 0)
      = ∑ i, ∑ k ∈ s, ∑ j, (if p i j then F i j k else 0) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ s, ∑ i, ∑ j, (if p i j then F i j k else 0) := sum_comm

theorem sum_sum_ite_cross {M : Type*} [AddCommMonoid M] (A : Finset (Fin n))
    (f : Fin n → Fin n → M) :
    ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then f a b else 0) = ∑ a ∈ A, ∑ b ∈ Aᶜ, f a b := by
  have h : ∀ a, ∑ b, (if a ∈ A ∧ b ∉ A then f a b else 0) =
      if a ∈ A then ∑ b ∈ Aᶜ, f a b else 0 := by
    intro a
    by_cases ha : a ∈ A
    · simp only [ha, true_and, ↓reduceIte]
      rw [← sum_filter]
      congr 1
      ext b
      simp
    · simp [ha]
  simp only [h]
  rw [← sum_filter]
  congr 1
  ext a
  simp

theorem sum_cross_tupleWeight (A : Finset (Fin n)) (y : Fin r → Fin n × Fin n)
    (hy : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) :
    ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then tupleWeight y b - tupleWeight y a else 0) =
      -((r * (#A + #Aᶜ) : ℕ) : ℤ) := by
  have hA : ∑ i ∈ A, tupleWeight y i = r := by
    rw [sum_tupleWeight, filter_true_of_mem fun l _ => (hy l).1,
      filter_false_of_mem fun l _ => (hy l).2]
    simp
  have hAc : ∑ i ∈ Aᶜ, tupleWeight y i = -r := by
    rw [sum_tupleWeight, filter_false_of_mem fun l _ => by simp [(hy l).1],
      filter_true_of_mem fun l _ => mem_compl.mpr (hy l).2]
    simp
  rw [sum_sum_ite_cross]
  simp only [sum_sub_distrib, sum_const]
  rw [← smul_sum, hAc, hA]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **The two-body terms cancel.** On an alternating form, at a tuple of index pairs `(a, b)`
with `a ∈ A`, `b ∉ A`, the operator `kostantOp A θ` of the action `θ` on the arguments
vanishes: the block Casimir acts on each argument by `n`, on each pair of arguments by an
exchange that cancels by alternation, and the cross trace acts by `-r n`. -/
theorem kostantOp_tupleOp_apply_eq_zero (A : Finset (Fin n)) {g : (Fin r → Fin n × Fin n) → V}
    (hg : IsAltForm g) (y : Fin r → Fin n × Fin n) (hy : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) :
    kostantOp A (fun i j => (tupleOp i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V))) g y = 0 := by
  have hcas : blockCasimir A (fun i j => (tupleOp i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V)))
      g y = ((r * (#A + #Aᶜ) : ℕ) : ℂ) • g y := by
    rw [blockCasimir_apply]
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, tupleOp_tupleOp_apply]
    simp only [sum_sum_ite_sum]
    have hmm : ∀ m, ∑ m', ∑ i, ∑ j, (if SameBlock A i j then slotOp i j (fun α => slotOp j i
        (fun β => g (update (update y m α) m' β)) (update y m α m')) (y m) else 0) =
          (#A + #Aᶜ) • g y := by
      intro m
      rw [← sum_erase_add _ _ (mem_univ m), sum_eq_zero fun m' hm' => ?_, zero_add]
      · simp only [update_self, update_idem]
        rw [sum_sameBlock_slotOp_diag A (fun β => g (update y m β)) (hy m)]
        simp only [update_eq_self]
      · have hne : m' ≠ m := ne_of_mem_erase hm'
        simp only [update_of_ne hne]
        have hc := sum_sameBlock_slotOp_cross A (fun α β => g (update (update y m α) m' β))
          (hy m).1 (hy m).2 (hy m').1 (hy m').2
        simp only [Prod.mk.eta] at hc
        rw [hc, hg.update_update_swap (Ne.symm hne)]
        abel
    rw [sum_congr rfl fun m _ => hmm m, sum_const, card_univ, Fintype.card_fin, smul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have htr : crossTrace A (fun i j => (tupleOp i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V)))
      g y = (-((r * (#A + #Aᶜ) : ℕ) : ℂ)) • g y := by
    rw [crossTrace_apply]
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, Pi.sub_apply, tupleOp_self_apply]
    have hpt : ∀ a b, (if a ∈ A ∧ b ∉ A then -((tupleWeight y a : ℤ) : ℂ) • g y -
        -((tupleWeight y b : ℤ) : ℂ) • g y else 0) =
        (((if a ∈ A ∧ b ∉ A then tupleWeight y b - tupleWeight y a else 0 : ℤ)) : ℂ) • g y := by
      intro a b
      split_ifs
      · push_cast
        rw [neg_smul, neg_smul, sub_neg_eq_add, sub_smul]
        abel
      · simp
    simp only [hpt, ← sum_smul, ← Int.cast_sum]
    rw [sum_cross_tupleWeight A y hy]
    push_cast
    rfl
  rw [kostantOp, LinearMap.add_apply, Pi.add_apply, hcas, htr, ← add_smul, add_neg_cancel,
    zero_smul]

end TwoBody

/-! ## The cross Casimir on harmonic forms -/

section Cross

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Module ℂ V] in
theorem cross_ite_left (A : Finset (Fin n)) (P Q : Fin n → Fin n → V) {c d : Fin n}
    (hc : c ∈ A) (hd : d ∉ A) (a b : Fin n) :
    (if a ∈ A ∧ b ∉ A then (if a = c then P a b else 0) - (if d = b then Q a b else 0) else 0) =
      (if a = c then (if b ∉ A then P c b else 0) else 0) -
        (if b = d then (if a ∈ A then Q a d else 0) else 0) := by
  by_cases hac : a = c <;> by_cases hbd : b = d
  · subst hac hbd
    simp [hc, hd]
  · subst hac
    simp [hc, hbd, Ne.symm hbd]
  · subst hbd
    by_cases ha : a ∈ A <;> simp [hd, hac, ha]
  · simp [hac, hbd, Ne.symm hbd]

omit [Module ℂ V] in
theorem cross_ite_right (A : Finset (Fin n)) (E : Fin n → Fin n → Fin n × Fin n → V)
    {c d : Fin n} (hc : c ∈ A) (hd : d ∉ A) (i j : Fin n) :
    (if SameBlock A i j then (if d = j then E i j (c, i) else 0) -
        (if c = i then E i j (j, d) else 0) else 0) =
      (if j = d then (if i ∉ A then E i d (c, i) else 0) else 0) -
        (if i = c then (if j ∈ A then E c j (j, d) else 0) else 0) := by
  by_cases hjd : j = d <;> by_cases hic : i = c
  · subst hjd hic
    simp [SameBlock, hc, hd]
  · subst hjd
    by_cases hi : i ∈ A
    · simp [SameBlock, hd, hic, hi]
    · simp [SameBlock, hd, hic, Ne.symm hic, hi]
  · subst hic
    by_cases hj : j ∈ A
    · simp [SameBlock, hc, hjd, Ne.symm hjd, hj]
    · simp [SameBlock, hc, hjd, hj]
  · simp [hjd, hic, Ne.symm hjd, Ne.symm hic]

variable {e : Fin n → Fin n → Module.End ℂ V}

/-- The commutators `[e_{ba}, e_{cd}]`, summed against `x(a, b)` over the index pairs
`a ∈ A`, `b ∉ A`, give the action of the block Casimir's mixed terms on the argument `(c, d)`. -/
theorem IsGLFamily.sum_cross_commutator (he : IsGLFamily e) (A : Finset (Fin n))
    (x : Fin n × Fin n → V) {β : Fin n × Fin n} (hβ : β.1 ∈ A ∧ β.2 ∉ A) :
    ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then e b a (e β.1 β.2 (x (a, b))) -
        e β.1 β.2 (e b a (x (a, b))) else 0) =
      ∑ i, ∑ j, (if SameBlock A i j then e i j (slotOp j i x β) else 0) := by
  obtain ⟨c, d⟩ := β
  obtain ⟨hc, hd⟩ := hβ
  have hL : ∀ a b, (if a ∈ A ∧ b ∉ A then e b a (e c d (x (a, b))) -
      e c d (e b a (x (a, b))) else 0) =
        (if a = c then (if b ∉ A then e b d (x (c, b)) else 0) else 0) -
          (if b = d then (if a ∈ A then e c a (x (a, d)) else 0) else 0) := by
    intro a b
    rw [he.apply_apply b a c d, add_sub_cancel_left]
    exact cross_ite_left A (fun a b => e b d (x (a, b))) (fun a b => e c a (x (a, b))) hc hd a b
  have hR : ∀ i j, (if SameBlock A i j then e i j (slotOp j i x (c, d)) else 0) =
      (if j = d then (if i ∉ A then e i d (x (c, i)) else 0) else 0) -
        (if i = c then (if j ∈ A then e c j (x (j, d)) else 0) else 0) := by
    intro i j
    rw [slotOp, map_sub, apply_ite (e i j), apply_ite (e i j), map_zero]
    exact cross_ite_right A (fun i j α => e i j (x α)) hc hd i j
  simp only [hL, hR, sum_sub_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]

theorem sum_sum_sum_comm {M : Type*} [AddCommMonoid M] {κ : Type*} [Fintype κ]
    (F : Fin n → Fin n → κ → M) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k :=
  calc ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ k, ∑ j, F i j k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, F i j k := sum_comm

/-- **The cross Casimir on harmonic forms.** Suppose `g` satisfies the update equation `hd`
and the slotwise contraction with `e_{ba}` vanishes (`hd'`). Then at tuples of pairs in
`A × Aᶜ`, the cross Casimir `∑_{a ∈ A, b ∉ A} e_{ba} e_{ab}` acts on the values of `g` as
`∑_{i ∼ j} e_{ij} θ_{ji}`. For alternating `g`, `hd` is the Koszul closedness equation on
these tuples. -/
theorem IsGLFamily.crossCasimir_apply_eq (he : IsGLFamily e) (A : Finset (Fin n))
    {g : (Fin r → Fin n × Fin n) → V}
    (hd : ∀ a b, a ∈ A → b ∉ A → ∀ y : Fin r → Fin n × Fin n,
      (∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) →
        e a b (g y) = ∑ k, e (y k).1 (y k).2 (g (update y k (a, b))))
    (hd' : ∀ (y : Fin r → Fin n × Fin n) (k : Fin r),
      ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then e b a (g (update y k (a, b))) else 0) = 0)
    (y : Fin r → Fin n × Fin n) (hy : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) :
    crossCasimir A e (g y) =
      ∑ i, ∑ j, (if SameBlock A i j then e i j (tupleOp j i g y) else 0) := by
  rw [crossCasimir_apply]
  have h1 : ∀ a b, (if a ∈ A ∧ b ∉ A then e b a (e a b (g y)) else 0) =
      ∑ k, ((if a ∈ A ∧ b ∉ A then e (y k).1 (y k).2 (e b a (g (update y k (a, b)))) else 0) +
        (if a ∈ A ∧ b ∉ A then e b a (e (y k).1 (y k).2 (g (update y k (a, b)))) -
          e (y k).1 (y k).2 (e b a (g (update y k (a, b)))) else 0)) := by
    intro a b
    split_ifs with hab
    · rw [hd a b hab.1 hab.2 y hy, map_sum]
      refine sum_congr rfl fun k _ => ?_
      abel
    · simp
  simp only [h1]
  rw [sum_sum_sum_comm]
  simp only [sum_add_distrib]
  have h2 : ∀ k, ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then
      e (y k).1 (y k).2 (e b a (g (update y k (a, b)))) else 0) = 0 := by
    intro k
    have : ∀ a b, (if a ∈ A ∧ b ∉ A then e (y k).1 (y k).2 (e b a (g (update y k (a, b))))
        else 0) = e (y k).1 (y k).2 (if a ∈ A ∧ b ∉ A then e b a (g (update y k (a, b)))
          else 0) := by
      intro a b
      split_ifs <;> simp
    simp only [this, ← map_sum, hd' y k, map_zero]
  simp only [h2, sum_const_zero, zero_add]
  simp only [fun k => he.sum_cross_commutator A (fun α => g (update y k α)) (hy k)]
  simp only [tupleOp_apply, map_sum]
  rw [sum_sum_ite_sum]

end Cross

/-! ## Kostant's identity -/

section Kostant

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Fin n → Fin n → Module.End ℂ V}

theorem formOp_apply' (e : Fin n → Fin n → Module.End ℂ V) (i j : Fin n)
    (g : (Fin r → Fin n × Fin n) → V) (y : Fin r → Fin n × Fin n) :
    formOp e i j g y = e i j (g y) + tupleOp i j g y := by
  rw [formOp, LinearMap.add_apply, Pi.add_apply]
  rfl

theorem formOp_formOp_apply (e : Fin n → Fin n → Module.End ℂ V) (i j k l : Fin n)
    (g : (Fin r → Fin n × Fin n) → V) (y : Fin r → Fin n × Fin n) :
    formOp e i j (formOp e k l g) y = e i j (e k l (g y)) + e i j (tupleOp k l g y) +
      e k l (tupleOp i j g y) + tupleOp i j (tupleOp k l g) y := by
  have hcomm : tupleOp i j ((e k l).compLeft (Fin r → Fin n × Fin n) g) y =
      e k l (tupleOp i j g y) := by
    have := LinearMap.congr_fun (commute_compLeft_tupleOp (V := V) (r := r) (e k l) i j).eq g
    exact (congrFun this y).symm
  rw [formOp_apply']
  show e i j (e k l (g y) + tupleOp k l g y) +
    tupleOp i j ((e k l).compLeft (Fin r → Fin n × Fin n) g + tupleOp k l g) y = _
  rw [map_add, map_add, Pi.add_apply, hcomm]
  abel

omit [Module ℂ V] in
theorem ite_add_zero' (p : Prop) [Decidable p] (u w : V) :
    (if p then u + w else 0) = (if p then u else 0) + (if p then w else 0) := by
  split_ifs <;> simp

omit [Module ℂ V] in
theorem ite_sub_zero' (p : Prop) [Decidable p] (u w : V) :
    (if p then u - w else 0) = (if p then u else 0) - (if p then w else 0) := by
  split_ifs <;> simp

/-- **Kostant's identity.** Let `e` satisfy the `𝔤𝔩_n` relations with Casimir element
`∑_{ij} e_{ij} e_{ji} = c`. Let `g` be an alternating `V`-valued function of `r` index pairs,
supported on the pairs `(a, b)` with `a ∈ A`, `b ∉ A`, closed for the Koszul differential of the
abelian Lie algebra spanned by these `E_{ab}` acting on `V` (`hd`). Suppose the algebraic
contraction `∑_{a ∈ A, b ∉ A} e_{ba} g(…, (a, b), …)` vanishes in every slot (`hd'`).
Then `kostantOp A Δ g = c g` for `Δ = formOp e`. -/
theorem IsGLFamily.kostantOp_formOp_eq (he : IsGLFamily e) (A : Finset (Fin n)) {c : ℂ}
    (hc : blockCasimir univ e = c • 1) {g : (Fin r → Fin n × Fin n) → V} (hg : IsAltForm g)
    (hs : IsBlockSupported A g)
    (hd : ∀ a b, a ∈ A → b ∉ A → ∀ y : Fin r → Fin n × Fin n,
      (∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) →
        e a b (g y) = ∑ k, e (y k).1 (y k).2 (g (update y k (a, b))))
    (hd' : ∀ (y : Fin r → Fin n × Fin n) (k : Fin r),
      ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then e b a (g (update y k (a, b))) else 0) = 0) :
    kostantOp A (fun i j => formOp e i j) g = c • g := by
  funext y
  by_cases hy : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A
  · have K1 := congrArg (fun T : Module.End ℂ V => T (g y)) (he.blockCasimir_univ_eq A)
    simp only [hc, LinearMap.smul_apply, Module.End.one_apply, kostantOp, LinearMap.add_apply,
      blockCasimir_apply, crossTrace_apply] at K1
    have K2 := kostantOp_tupleOp_apply_eq_zero A hg y hy
    rw [kostantOp, LinearMap.add_apply, Pi.add_apply, blockCasimir_apply, crossTrace_apply] at K2
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, Pi.sub_apply] at K2
    have K3 := he.crossCasimir_apply_eq A hd hd' y hy
    have hS : ∑ i, ∑ j, (if SameBlock A i j then e j i (tupleOp i j g y) else 0) =
        ∑ i, ∑ j, (if SameBlock A i j then e i j (tupleOp j i g y) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : SameBlock A i j
      · simp only [h, h.symm, ↓reduceIte]
      · have h' : ¬SameBlock A j i := fun h' => h h'.symm
        simp only [h, h', ↓reduceIte]
    rw [Pi.smul_apply, K1, K3, kostantOp, LinearMap.add_apply, Pi.add_apply, blockCasimir_apply,
      crossTrace_apply]
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, Pi.sub_apply, formOp_formOp_apply]
    simp only [formOp_apply']
    simp only [ite_add_zero', sum_add_distrib, add_sub_add_comm, hS]
    rw [two_smul, eq_neg_of_add_eq_zero_left K2]
    abel
  · simp only [not_forall] at hy
    obtain ⟨m, hm⟩ := hy
    rw [hs.kostantOp y m hm, Pi.smul_apply, hs y m hm, smul_zero]

end Kostant

end Langlands.Archimedean
