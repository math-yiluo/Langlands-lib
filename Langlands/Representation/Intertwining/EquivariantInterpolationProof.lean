import Langlands.Representation.Intertwining.EquivariantInterpolation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring

/-! # Equivariant extension by averaging after denominator clearing -/

noncomputable section

namespace Langlands

universe uK uW uX uV

namespace EquivariantInterpolation

variable {K : Type uK} [Field K] {W : Type uW} [Group W] [Fintype W]
  {X : Type uX} [MulAction W X] {V : Type uV} [AddCommGroup V] [Module K V]
  (R : Subalgebra K (X → K))

private theorem selector [CharZero K] (x₀ : X)
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ R, f x ≠ f y)
    (D : W → X → K) (hD : ∀ w, D w ∈ R) (hne : ∀ w, D w x₀ ≠ 0) :
    ∃ p : X → K, (∑ w : W, p (w • x₀)) = 1 ∧
      (∀ w : W, w • x₀ ≠ x₀ → p (w • x₀) = 0) ∧
      ∀ w, ∃ q ∈ R, ∀ x, p x = q x * D w x := by
  classical
  have h (w : W) : ∃ f ∈ R, f x₀ ≠ 0 ∧ (w • x₀ ≠ x₀ → f (w • x₀) = 0) := by
    by_cases hw : w • x₀ = x₀
    · exact ⟨1, R.one_mem, one_ne_zero, fun h => (h hw).elim⟩
    obtain ⟨f, hf, he⟩ := hsep _ _ (Ne.symm hw)
    refine ⟨f - algebraMap K (X → K) (f (w • x₀)), R.sub_mem hf (R.algebraMap_mem _),
      sub_ne_zero.mpr he, fun _ => sub_self _⟩
  choose f hf hn hz using h
  let r := ∏ w, f w
  let t := ∏ w, D w
  have hr : r ∈ R := R.prod_mem fun w _ => hf w
  have hr₀ : r x₀ ≠ 0 := by
    unfold r
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hn w
  have ht₀ : t x₀ ≠ 0 := by
    unfold t
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hne w
  let S := Finset.univ.filter (fun w : W => w • x₀ = x₀)
  have hs : (S.card : K) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, by simp [S]⟩)
  let c := ((S.card : K) * (r x₀ * t x₀))⁻¹
  let p (x : X) := c * (r x * t x)
  have hp (w : W) (hw : w • x₀ ≠ x₀) : p (w • x₀) = 0 := by
    have he : r (w • x₀) = 0 := by
      unfold r
      rw [Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ w) (hz w hw)
    simp [p, he]
  refine ⟨p, ?_, hp, fun w => ?_⟩
  · calc
      _ = ∑ _w ∈ S, p x₀ := by
        unfold S
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w _
        split <;> rename_i hw
        · rw [hw]
        · exact hp w hw
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, show p x₀ = c * (r x₀ * t x₀) from rfl,
          mul_left_comm, inv_mul_cancel₀ (mul_ne_zero hs (mul_ne_zero hr₀ ht₀))]
  · refine ⟨algebraMap K (X → K) c * (r * ∏ v ∈ Finset.univ.erase w, D v),
      R.mul_mem (R.algebraMap_mem _) (R.mul_mem hr (R.prod_mem fun v _ => hD v)), fun x => ?_⟩
    change c * (r x * t x) = c * (r x * (∏ v ∈ Finset.univ.erase w, D v) x) * D w x
    rw [mul_assoc, mul_assoc]
    congr 2
    exact congrFun (Finset.prod_erase_mul Finset.univ D (Finset.mem_univ w)).symm x

private theorem entries_mul [Module.Finite K V] (F G : X → Module.End K V)
    (d e : X → K)
    (hF : ∀ (ℓ : V →ₗ[K] K) (z : V), (fun x => d x * ℓ (F x z)) ∈ R)
    (hG : ∀ (ℓ : V →ₗ[K] K) (z : V), (fun x => e x * ℓ (G x z)) ∈ R)
    (ℓ : V →ₗ[K] K) (z : V) : (fun x => d x * e x * ℓ (F x (G x z))) ∈ R := by
  let b := Module.finBasis K V
  have eq : (fun x => d x * e x * ℓ (F x (G x z))) =
      ∑ i, (fun x => d x * ℓ (F x (b i))) * (fun x => e x * b.coord i (G x z)) := by
    funext x
    rw [Finset.sum_apply]
    conv_lhs => rw [← b.sum_repr (G x z), map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, smul_eq_mul, Pi.mul_apply]
    change _ = d x * ℓ (F x (b i)) * (e x * b.repr (G x z) i)
    ring
  rw [eq]
  exact R.sum_mem fun i _ => R.mul_mem (hF _ _) (hG _ _)

end EquivariantInterpolation

open EquivariantInterpolation

/-- Extend an endomorphism at a point by a weighted sum of its conjugates. -/
theorem equivariantInterpolation : EquivariantInterpolation.{uK,uW,uX,uV} := by
  classical
  intro K _ _ W _ _ X _ V _ _ _ R hsep hact A h1 hmul hreg x₀ L hL
  let _ := Fintype.ofFinite W
  choose d hd hn hA using hreg
  let D (w : W) (x : X) := d w⁻¹ x * d w (w⁻¹ • x)
  obtain ⟨p, hp, hz, hq⟩ := selector R x₀ hsep D
    (fun w => R.mul_mem (hd _) (hact _ _ (hd _))) (fun w => mul_ne_zero (hn _ _) (hn _ _))
  let C (w : W) (x : X) := A w⁻¹ (w • x) * L * A w x
  let E (x : X) := ∑ w : W, p (w • x) • C w x
  refine ⟨E, ?_, ?_, ?_⟩
  · calc
      E x₀ = ∑ w : W, p (w • x₀) • L := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w • x₀ = x₀
        · have hC : C w x₀ = L := by
            unfold C
            rw [mul_assoc, hL w hw, ← mul_assoc, ← hmul, inv_mul_cancel, h1, one_mul]
          rw [hC]
        · rw [hz w hw, zero_smul, zero_smul]
      _ = L := by rw [← Finset.sum_smul, hp, one_smul]
  · intro v x
    unfold E
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulRight v)
    intro w
    change _ = A v x * (p ((w * v) • x) • C (w * v) x)
    rw [smul_mul_assoc, mul_smul_comm, mul_smul]
    congr 1
    have hi : A v x * A (w * v)⁻¹ ((w * v) • x) = A w⁻¹ (w • v • x) := by
      have hh := hmul v (w * v)⁻¹ ((w * v) • x)
      rw [inv_smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at hh
      rw [← mul_smul, hh, mul_inv_rev]
    unfold C
    rw [← mul_assoc, ← mul_assoc, hi, hmul w v, mul_assoc]
  · intro ℓ z
    have he : (fun x => ℓ (E x z)) = ∑ w : W, fun x => p (w • x) * ℓ (C w x z) := by
      funext x
      simp only [E, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        smul_eq_mul, Finset.sum_apply]
    rw [he]
    apply R.sum_mem
    intro w _
    obtain ⟨q, hqR, hqD⟩ := hq w
    have hC := entries_mul R (fun x => A w⁻¹ (w • x)) (fun x => L * A w x)
      (fun x => d w⁻¹ (w • x)) (d w) (fun l v => hact w _ (hA w⁻¹ l v))
      (fun l v => hA w (l.comp L) v) ℓ z
    have heq : (fun x => p (w • x) * ℓ (C w x z)) =
        (fun x => q (w • x)) * (fun x => d w⁻¹ (w • x) * d w x * ℓ (C w x z)) := by
      funext x
      rw [Pi.mul_apply, hqD, mul_assoc]
      simp only [D, inv_smul_smul]
    rw [heq]
    exact R.mul_mem (hact w _ hqR) hC

end Langlands
