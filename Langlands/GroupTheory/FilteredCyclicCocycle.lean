import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! # Cyclic cocycles in groups with a divisible abelian filtration -/

namespace Langlands.GroupTheory.FilteredCyclicCocycle

variable {P : Type*} [Group P]

/-- The partial products `a σ(a) ⋯ σ^{j-1}(a)` of a cochain of the cyclic group generated
by `σ`. The cocycle condition for a group of order `m` is `partialProd σ a m = 1`. -/
def partialProd (σ : P →* P) (a : P) : ℕ → P
  | 0 => 1
  | j + 1 => partialProd σ a j * (⇑σ)^[j] a

@[simp] theorem partialProd_zero (σ : P →* P) (a : P) : partialProd σ a 0 = 1 := rfl

theorem partialProd_succ (σ : P →* P) (a : P) (j : ℕ) :
    partialProd σ a (j + 1) = partialProd σ a j * (⇑σ)^[j] a := rfl

theorem iterate_map_mul' (σ : P →* P) (j : ℕ) (x y : P) :
    (⇑σ)^[j] (x * y) = (⇑σ)^[j] x * (⇑σ)^[j] y := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_mul, ih]

theorem iterate_map_inv' (σ : P →* P) (j : ℕ) (x : P) :
    (⇑σ)^[j] x⁻¹ = ((⇑σ)^[j] x)⁻¹ := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_inv, ih]

/-- `a σ(p_j) = p_{j+1}`. -/
theorem mul_map_partialProd (σ : P →* P) (a : P) (j : ℕ) :
    a * σ (partialProd σ a j) = partialProd σ a (j + 1) := by
  induction j with
  | zero => simp [partialProd]
  | succ j ih =>
    rw [partialProd_succ, map_mul, ← mul_assoc, ih, partialProd_succ (j := j + 1),
      Function.iterate_succ_apply']

/-- The partial products of a twisted cochain `v⁻¹ a σ(v)`. -/
theorem partialProd_twist (σ : P →* P) (a v : P) (j : ℕ) :
    partialProd σ (v⁻¹ * a * σ v) j = v⁻¹ * partialProd σ a j * (⇑σ)^[j] v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [partialProd_succ, ih, partialProd_succ, iterate_map_mul', iterate_map_mul',
      iterate_map_inv', ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    group

theorem partialProd_mem (σ : P →* P) {S : Subgroup P} (hσ : ∀ x ∈ S, σ x ∈ S) {a : P}
    (ha : a ∈ S) (j : ℕ) : partialProd σ a j ∈ S := by
  have hit : ∀ i, (⇑σ)^[i] a ∈ S := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => rw [Function.iterate_succ_apply']; exact hσ _ ih
  induction j with
  | zero => exact S.one_mem
  | succ j ih => exact S.mul_mem ih (hit j)

/-- The partial products of a coboundary `v⁻¹ σ(v)` are `v⁻¹ σ^j(v)`. -/
theorem partialProd_inv_mul_map (σ : P →* P) (v : P) (j : ℕ) :
    partialProd σ (v⁻¹ * σ v) j = v⁻¹ * (⇑σ)^[j] v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [partialProd_succ, ih, iterate_map_mul', iterate_map_inv', ← Function.iterate_succ_apply]
    group

/-- A homomorphism intertwining `σ` and `τ` carries partial products to partial products. -/
theorem map_partialProd {Q : Type*} [Group Q] (ι : P →* Q) (σ : P →* P) (τ : Q →* Q)
    (h : ∀ x, ι (σ x) = τ (ι x)) (a : P) (j : ℕ) :
    ι (partialProd σ a j) = partialProd τ (ι a) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [partialProd_succ, partialProd_succ, map_mul, ih,
      Function.Semiconj.iterate_right (f := ⇑ι) h j a]

/-- The products `p_0 p_1 ⋯ p_{j-1}` of partial products. -/
def prodPartial (σ : P →* P) (a : P) : ℕ → P
  | 0 => 1
  | j + 1 => prodPartial σ a j * partialProd σ a j

variable {W : Type*} [AddCommGroup W]

/-- A map that is additive on a subgroup sends `1` to `0` and inverses to negatives. -/
theorem map_one_of_additive {S : Subgroup P} {q : P → W}
    (hq : ∀ x ∈ S, ∀ y ∈ S, q (x * y) = q x + q y) : q 1 = 0 := by
  have h := hq 1 S.one_mem 1 S.one_mem
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem map_inv_of_additive {S : Subgroup P} {q : P → W}
    (hq : ∀ x ∈ S, ∀ y ∈ S, q (x * y) = q x + q y) {x : P} (hx : x ∈ S) : q x⁻¹ = -q x := by
  have h := hq x hx x⁻¹ (S.inv_mem hx)
  rw [mul_inv_cancel, map_one_of_additive hq] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem map_pow_of_additive {S : Subgroup P} {q : P → W}
    (hq : ∀ x ∈ S, ∀ y ∈ S, q (x * y) = q x + q y) {x : P} (hx : x ∈ S) (n : ℕ) :
    q (x ^ n) = n • q x := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, map_one_of_additive hq]
  | succ n ih => rw [pow_succ, hq _ (S.pow_mem hx n) _ hx, ih, succ_nsmul]

/-- One step of the descent: a cocycle in a filtration step is cohomologous, by an element
of that step, to a cocycle in the next step. -/
theorem exists_twist_mem_next (σ : P →* P) (m : ℕ)
    {S S' : Subgroup P} (hσ : ∀ x ∈ S, σ x ∈ S) (hσ' : ∀ x ∈ S', σ x ∈ S')
    (q : P → W) (hq : ∀ x ∈ S, ∀ y ∈ S, q (x * y) = q x + q y)
    (hker : ∀ x ∈ S, q x = 0 ↔ x ∈ S')
    (hdiv : ∀ x ∈ S, ∃ y ∈ S, m • q y = q x)
    (htor : ∀ w : W, m • w = 0 → w = 0)
    {a : P} (ha : a ∈ S) (hcoc : partialProd σ a m = 1) :
    ∃ v ∈ S, v⁻¹ * a * σ v ∈ S' := by
  have hp : ∀ j, partialProd σ a j ∈ S := partialProd_mem σ hσ ha
  -- The products `y_j = p_0 ⋯ p_{j-1}` and their images.
  have hy : ∀ j, prodPartial σ a j ∈ S := by
    intro j
    induction j with
    | zero => exact S.one_mem
    | succ j ih => exact S.mul_mem ih (hp j)
  have hqy : ∀ j, q (prodPartial σ a j) = ∑ i ∈ Finset.range j, q (partialProd σ a i) := by
    intro j
    induction j with
    | zero => simp [prodPartial, map_one_of_additive hq]
    | succ j ih => rw [prodPartial, hq _ (hy j) _ (hp j), ih, Finset.sum_range_succ]
  have hqσy : ∀ j, q (σ (prodPartial σ a j)) =
      ∑ i ∈ Finset.range j, q (σ (partialProd σ a i)) := by
    intro j
    induction j with
    | zero => simp [prodPartial, map_one_of_additive hq]
    | succ j ih =>
      rw [prodPartial, map_mul, hq _ (hσ _ (hy j)) _ (hσ _ (hp j)), ih, Finset.sum_range_succ]
  -- `q (σ p_i) = q (p_{i+1}) - q a`.
  have hqσp : ∀ i, q (σ (partialProd σ a i)) = q (partialProd σ a (i + 1)) - q a := by
    intro i
    rw [← mul_map_partialProd, hq _ ha _ (hσ _ (hp i))]
    abel
  -- Hence `q (σ y_m) = q y_m - m • q a`.
  have hshift : q (σ (prodPartial σ a m)) = q (prodPartial σ a m) - m • q a := by
    rw [hqσy, hqy]
    simp only [hqσp]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    congr 1
    have h1 := Finset.sum_range_succ (fun i => q (partialProd σ a i)) m
    have h2 := Finset.sum_range_succ' (fun i => q (partialProd σ a i)) m
    rw [hcoc] at h1
    rw [partialProd_zero] at h2
    rw [h1] at h2
    exact (add_right_cancel h2).symm
  -- Divide `y_m` by `m` in the quotient.
  obtain ⟨v, hv, hvq⟩ := hdiv _ (hy m)
  refine ⟨v, hv, ?_⟩
  have hvσ : q (σ (v ^ m)) = q (σ (prodPartial σ a m)) := by
    have hd : (v ^ m)⁻¹ * prodPartial σ a m ∈ S' := by
      refine (hker _ (S.mul_mem (S.inv_mem (S.pow_mem hv m)) (hy m))).1 ?_
      rw [hq _ (S.inv_mem (S.pow_mem hv m)) _ (hy m), map_inv_of_additive hq (S.pow_mem hv m),
        map_pow_of_additive hq hv, hvq, neg_add_cancel]
    have hd' := (hker _ (hσ _ (S.mul_mem (S.inv_mem (S.pow_mem hv m)) (hy m)))).2 (hσ' _ hd)
    rw [map_mul, map_inv, hq _ (S.inv_mem (hσ _ (S.pow_mem hv m))) _ (hσ _ (hy m)),
      map_inv_of_additive hq (hσ _ (S.pow_mem hv m))] at hd'
    exact (neg_add_eq_zero.mp hd')
  have hmem : v⁻¹ * a * σ v ∈ S := S.mul_mem (S.mul_mem (S.inv_mem hv) ha) (hσ _ hv)
  refine (hker _ hmem).1 (htor _ ?_)
  rw [hq _ (S.mul_mem (S.inv_mem hv) ha) _ (hσ _ hv), hq _ (S.inv_mem hv) _ ha,
    map_inv_of_additive hq hv, nsmul_add, nsmul_add, neg_nsmul, hvq]
  rw [map_pow, map_pow_of_additive hq (hσ _ hv)] at hvσ
  rw [hvσ, hshift]
  abel

/-- **Vanishing of cyclic cohomology for a divisible abelian filtration.** Let `σ` be an
endomorphism of a group `P` with `σ^m = id`, and let `S 0 ⊇ S 1 ⊇ ⋯` be `σ`-stable subgroups
with `S N = 1`. Suppose that each `S k` maps to an additive group `W k` without `m`-torsion
by a map `q k` that is additive on `S k`, has kernel `S (k + 1)` there, and has an image
divisible by `m`. Then every cocycle `a ∈ S k` of the cyclic group of order `m`
(`a σ(a) ⋯ σ^{m-1}(a) = 1`) is a coboundary `b⁻¹ σ(b)` with `b ∈ S k`. -/
theorem exists_eq_inv_mul_map {W : ℕ → Type*} [∀ k, AddCommGroup (W k)]
    (σ : P →* P) (m : ℕ) (hm : ∀ x, (⇑σ)^[m] x = x)
    (S : ℕ → Subgroup P) (hS : ∀ k, S (k + 1) ≤ S k) (hσ : ∀ k, ∀ x ∈ S k, σ x ∈ S k)
    (N : ℕ) (hN : S N = ⊥) (q : ∀ k, P → W k)
    (hq : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, q k (x * y) = q k x + q k y)
    (hker : ∀ k, ∀ x ∈ S k, q k x = 0 ↔ x ∈ S (k + 1))
    (hdiv : ∀ k, ∀ x ∈ S k, ∃ y ∈ S k, m • q k y = q k x)
    (htor : ∀ k, ∀ w : W k, m • w = 0 → w = 0)
    (k : ℕ) {a : P} (ha : a ∈ S k) (hcoc : partialProd σ a m = 1) :
    ∃ b ∈ S k, a = b⁻¹ * σ b := by
  have hanti : Antitone S := antitone_nat_of_succ_le hS
  suffices H : ∀ j k, N ≤ k + j → ∀ a ∈ S k, partialProd σ a m = 1 → ∃ b ∈ S k, a = b⁻¹ * σ b
    from H N k (Nat.le_add_left N k) a ha hcoc
  intro j
  induction j with
  | zero =>
    intro k hk a ha _
    have ha1 : a = 1 := by
      have := hanti (by omega : N ≤ k) ha
      rwa [hN, Subgroup.mem_bot] at this
    exact ⟨1, (S k).one_mem, by rw [ha1, map_one, inv_one, one_mul]⟩
  | succ j ih =>
    intro k hk a ha hcoc
    obtain ⟨v, hv, ha'⟩ := exists_twist_mem_next σ m (hσ k) (hσ (k + 1)) (q k) (hq k)
      (hker k) (hdiv k) (htor k) ha hcoc
    have hcoc' : partialProd σ (v⁻¹ * a * σ v) m = 1 := by
      rw [partialProd_twist, hcoc, hm, mul_one, inv_mul_cancel]
    obtain ⟨b', hb', hab'⟩ := ih (k + 1) (by omega) _ ha' hcoc'
    refine ⟨b' * v⁻¹, (S k).mul_mem (hS k hb') ((S k).inv_mem hv), ?_⟩
    have h : a = v * (v⁻¹ * a * σ v) * (σ v)⁻¹ := by group
    rw [h, hab', map_mul, map_inv]
    group

end Langlands.GroupTheory.FilteredCyclicCocycle
