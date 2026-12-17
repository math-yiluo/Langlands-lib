import Langlands.Global.GeneralLinearResidualDatumPointProducts
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # Inversion products from adjacent steps in a reduced decomposition -/
noncomputable section
open Langlands.GeneralLinear
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α X Y : Type*} {s : X → Fin b → ℂ} {L : Fin b → α}
    {w : Equiv.Perm (Fin b)} {i j : Fin b}
local notation "Z" => (Fin b → ℂ)

/-- Appending a swap of adjacent target positions introduces the pair of
source positions that currently occupy them. -/
theorem inversions_swap_mul (hij : i.val + 1 = j.val) (hw : w.symm i < w.symm j) :
    permutationInversions b (Equiv.swap i j * w) =
      insert (w.symm i, w.symm j) (permutationInversions b w) := by
  have ha : (Equiv.swap i j * w)⁻¹ j < (Equiv.swap i j * w)⁻¹ i := by
    simpa only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right] using (show w⁻¹ i < w⁻¹ j from hw)
  have hl := permutationInversionCount_mul_simpleReflection hij ha
  rw [permutationInversionCount_inv (Equiv.swap i j * w), simpleReflection, mul_inv_rev,
    Equiv.swap_inv, mul_assoc, Equiv.swap_mul_self,
    mul_one, permutationInversionCount_inv] at hl
  have hlen : permutationInversionCount b (Equiv.swap i j * w) =
      permutationInversionCount b (Equiv.swap i j) + permutationInversionCount b w := by
    rw [← hl, add_comm _ 1]
    exact congrArg (· + permutationInversionCount b w) (permutationInversionCount_simpleReflection hij).symm
  rw [(permutationInversions_mul_of_length_additive _ _ hlen).1,
    permutationInversions_adjacentSwap hij, Finset.map_singleton, Finset.union_comm,
    Finset.singleton_union]
  rfl

theorem inversionProductSpan_mul_pair {f : Z → ℂ} (hf : f ∈ inversionProductSpan L w)
    (hij : i.val + 1 = j.val) (hw : w.symm i < w.symm j)
    {g : ℂ → ℂ} (hg : HasPairClearing g (L (w.symm i) = L (w.symm j))) :
    (fun z : Z => f z * g (z (w.symm i) - z (w.symm j))) ∈
      inversionProductSpan L (Equiv.swap i j * w) := by
  let p := (w.symm i, w.symm j)
  have hn : p ∉ permutationInversions b w := by
    have hlt : i < j := by rw [Fin.lt_def]; omega
    simp only [mem_permutationInversions_iff, p, Equiv.apply_symm_apply, not_and]
    exact fun _ => not_lt_of_gt hlt
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨r, hr, rfl⟩ := h
    refine Submodule.subset_span ⟨Function.update r p g, ?_, ?_⟩
    · intro q hq
      rw [inversions_swap_mul hij hw, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · rw [Function.update_self]
        exact hg
      · rw [Function.update_of_ne (show q ≠ p from fun h => hn (h ▸ hq))]
        exact hr q hq
    · funext z
      rw [inversions_swap_mul hij hw, Finset.prod_insert hn, Function.update_self, mul_comm]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun q hq => ?_)
      rw [Function.update_of_ne (show q ≠ p from fun h => hn (h ▸ hq))]
  | zero =>
    simp only [Pi.zero_apply, zero_mul]
    exact Submodule.zero_mem _
  | add f h _ _ hf hh => simpa only [Pi.add_apply, add_mul, ← Pi.add_def] using
      (Submodule.add_mem _ hf hh)
  | smul c f _ hf => simpa only [Pi.smul_apply, smul_mul_assoc, ← Pi.smul_def] using
      (Submodule.smul_mem _ c hf)

theorem gapProductSpan.mul_pair {f : X → ℂ} (hf : f ∈ gapProductSpan s L w)
    (hij : i.val + 1 = j.val) (hw : w.symm i < w.symm j)
    {g : ℂ → ℂ} (hg : HasPairClearing g (L (w.symm i) = L (w.symm j))) :
    (fun x => f x * g (s x (w.symm i) - s x (w.symm j))) ∈
      gapProductSpan s L (Equiv.swap i j * w) := by
  obtain ⟨r, hr, A, he⟩ := hf
  exact ⟨_, inversionProductSpan_mul_pair hr hij hw hg, A,
    fun x hx => congrArg (· * _) (he x hx)⟩

theorem gapProductSpan.const (s : X → Fin b → ℂ) (L : Fin b → α) (c : ℂ) :
    (fun _ : X => c) ∈ gapProductSpan s L 1 := by
  have h : (fun _ : Z => (1 : ℂ)) ∈ inversionProductSpan L 1 := by
    refine Submodule.subset_span ⟨fun _ _ => 1, ?_, ?_⟩ <;>
      simp [permutationInversions_id_eq_empty]
  exact ⟨_, Submodule.smul_mem _ c h, 0, fun _ _ => mul_one _⟩

/-- A value after one adjacent interchange is a finite sum of values before
it, multiplied by functions of the newly crossed difference. -/
def IsAdjacentProductStep (s : X → Fin b → ℂ) (L : Fin b → α)
    (w : Equiv.Perm (Fin b)) (i j : Fin b) (f : Y → X → ℂ) (g : X → ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Y) (r : Fin m → ℂ → ℂ) (A : ℝ),
    (∀ t, HasPairClearing (r t) (L (w.symm i) = L (w.symm j))) ∧
    ∀ x, (∀ a k, a < k → A < (s x a).re - (s x k).re) →
      g x = ∑ t, f (p t) x * r t (s x (w.symm i) - s x (w.symm j))

theorem IsAdjacentProductStep.mem {f : Y → X → ℂ} {g : X → ℂ}
    (h : IsAdjacentProductStep s L w i j f g)
    (hij : i.val + 1 = j.val) (hw : w.symm i < w.symm j)
    (hf : ∀ p, f p ∈ gapProductSpan s L w) :
    g ∈ gapProductSpan s L (Equiv.swap i j * w) := by
  obtain ⟨m, p, r, A, hr, he⟩ := h
  refine gapProductSpan.congr (A := A) (Submodule.sum_mem _
    (t := Finset.univ) (fun t _ => gapProductSpan.mul_pair (hf (p t)) hij hw (hr t))) ?_
  intro x hx
  rw [Finset.sum_apply, he x hx]

/-- Induct on length, removing the last interchange by a descent of the
inverse permutation. -/
theorem mem_gapProductSpan_of_adjacent {f : Equiv.Perm (Fin b) → Y → X → ℂ}
    (h₁ : ∀ p, ∃ (c : ℂ) (A : ℝ), ∀ x,
      (∀ a k, a < k → A < (s x a).re - (s x k).re) → f 1 p x = c)
    (hs : ∀ v : Equiv.Perm (Fin b), ∀ i j : Fin b, i.val + 1 = j.val → v.symm i < v.symm j →
      ∀ p, IsAdjacentProductStep s L v i j (f v) (f (Equiv.swap i j * v) p))
    (w : Equiv.Perm (Fin b)) (p : Y) : f w p ∈ gapProductSpan s L w := by
  induction w using WellFounded.induction (measure (fun u => permutationInversionCount b u)).wf
      generalizing p with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      obtain ⟨c, A, he⟩ := h₁ p
      exact gapProductSpan.congr (gapProductSpan.const s L c) (A := A) fun x hx => (he x hx).symm
    obtain ⟨i, j, hij, hlt⟩ := PositiveSpherical.exists_adjacent_descent (inv_ne_one.mpr hw)
    let v := Equiv.swap i j * w
    have hv : v.symm i < v.symm j := by
      change v⁻¹ i < v⁻¹ j
      simpa only [v, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using hlt
    have hvw : permutationInversionCount b v < permutationInversionCount b w := by
      have hlen := permutationInversionCount_mul_simpleReflection hij.symm hlt
      rw [← permutationInversionCount_inv v, ← permutationInversionCount_inv w, ← hlen]
      unfold v
      rw [mul_inv_rev, Equiv.swap_inv]
      exact Nat.lt_succ_self _
    have hh := (hs v i j hij.symm hv p).mem hij.symm hv (ih v hvw)
    simpa only [v, ← mul_assoc, Equiv.swap_mul_self, one_mul] using hh

end Langlands.Global.GeneralLinearResidual
