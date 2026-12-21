import Langlands.Stabilization.Ordinary.Spectral.Peak
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Separating an orbit by finitely many translated multipliers -/

noncomputable section
set_option autoImplicit false

open scoped ComplexConjugate Real

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {X I : Type*} (W : Type*) [Group W] [Fintype W] [MulAction W X]

/-- Orbit sums of a seed times monomials of degree at most twice the group order. -/
def orbitMoment (g : X → ℂ) (z : I → X → ℂ)
    (p : (W ⊕ W → I) × Finset (W ⊕ W)) (x : X) : ℂ :=
  ∑ w : W, g (w • x) * ∏ j ∈ p.2, z (p.1 j) (w • x)

variable {W} {g : X → ℂ} {z : I → X → ℂ}

theorem orbitMoment_smul (p : (W ⊕ W → I) × Finset (W ⊕ W)) (w : W) (x : X) :
    orbitMoment W g z p (w • x) = orbitMoment W g z p x := by
  unfold orbitMoment
  exact Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun v => by simp [mul_smul])

private theorem expand_moment (g : X → ℂ) (z : I → X → ℂ)
    (a : W ⊕ W → I) (c : W ⊕ W → ℂ) (x : X) [DecidableEq W] :
    (∑ w : W, g (w • x) * ∏ j, (z (a j) (w • x) + c j)) =
      ∑ s : Finset (W ⊕ W), orbitMoment W g z (a, s) x * ∏ j ∈ sᶜ, c j := by
  simp_rw [Fintype.prod_add _ c, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [orbitMoment, Finset.sum_mul, mul_assoc]

variable (W) in
private theorem interpolate [Nonempty I] (hz : ∀ x y, (∀ i, z i x = z i y) → x = y)
    (ν : X) (hg : g ν ≠ 0) (x : X) :
    ∃ a : W ⊕ W → I, ∃ c : W ⊕ W → ℂ,
      (∑ w : W, g (w • ν) * ∏ j, (z (a j) (w • ν) + c j)) ≠ 0 ∧
      ((¬∃ w : W, w • x = ν) →
        (∑ w : W, g (w • x) * ∏ j, (z (a j) (w • x) + c j)) = 0) := by
  classical
  let y : W ⊕ W → X := Sum.elim (fun w => w • ν) (fun w => w • x)
  have h (j : W ⊕ W) : ∃ i : I, ∃ b : ℂ, z i ν + b ≠ 0 ∧
      (y j ≠ ν → z i (y j) + b = 0) := by
    by_cases hj : y j = ν
    · let i : I := Classical.arbitrary I
      refine ⟨i, 1 - z i ν, ?_, fun h => (h hj).elim⟩
      simp
    · obtain ⟨i, hi⟩ := not_forall.mp (mt (hz _ _) hj)
      exact ⟨i, -z i (y j), sub_ne_zero.mpr (Ne.symm hi), fun _ => add_neg_cancel _⟩
  choose a c ha hc using h
  let p (t : X) := ∏ j, (z (a j) t + c j)
  have hp : p ν ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  have hzero (j : W ⊕ W) (hj : y j ≠ ν) : p (y j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hc j hj)
  refine ⟨a, c, ?_, fun hx => ?_⟩
  · let s := Finset.univ.filter fun w : W => w • ν = ν
    have hs : 0 < s.card := Finset.card_pos.mpr ⟨1, by simp [s]⟩
    have eq : (∑ w : W, g (w • ν) * p (w • ν)) = ∑ _w ∈ s, g ν * p ν := by
      unfold s
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      split
      · next h => rw [h]
      · next h =>
        have h' : p (w • ν) = 0 := hzero (.inl w) h
        rw [h', mul_zero]
    change (∑ w : W, g (w • ν) * p (w • ν)) ≠ 0
    rw [eq, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hs.ne') (mul_ne_zero hg hp)
  · apply Finset.sum_eq_zero
    intro w _
    exact mul_eq_zero_of_right _ (hzero (.inr w) (fun h => hx ⟨w, h⟩))

variable (W) in
theorem orbitMoment_nonzero [Nonempty I] (hz : ∀ x y, (∀ i, z i x = z i y) → x = y)
    (ν : X) (hg : g ν ≠ 0) : ∃ p, orbitMoment W g z p ν ≠ 0 := by
  classical
  obtain ⟨a, c, h, _⟩ := interpolate W hz ν hg ν
  rw [expand_moment g z a c ν] at h
  by_contra! h0
  exact h (Finset.sum_eq_zero fun i _ => by rw [h0, zero_mul])

theorem orbitMoment_fibre [Nonempty I] (hz : ∀ x y, (∀ i, z i x = z i y) → x = y)
    (ν : X) (hg : g ν ≠ 0) (x : X) :
    (∀ p, orbitMoment W g z p x = orbitMoment W g z p ν) ↔ ∃ w : W, w • x = ν := by
  classical
  constructor
  · intro he
    by_contra hn
    obtain ⟨a, c, h, h'⟩ := interpolate W hz ν hg x
    specialize h' hn
    rw [expand_moment g z a c ν] at h
    rw [expand_moment g z a c x] at h'
    exact h (by simpa only [he] using h')
  · rintro ⟨w, rfl⟩ p
    exact (orbitMoment_smul p w x).symm

private theorem eq_of_exp_pair {x y : ℂ} (h : Complex.exp x = Complex.exp y)
    (h' : Complex.exp ((↑(√2 : ℝ) : ℂ) * x) = Complex.exp ((↑(√2 : ℝ) : ℂ) * y)) :
    x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h'
  by_cases hn0 : n = 0
  · simpa [hn0] using hn
  have hp : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have he : (↑(√2 : ℝ) : ℂ) * n = m := by
    rw [hn, mul_add, ← mul_assoc, add_right_inj] at hm
    exact mul_right_cancel₀ hp hm
  exfalso
  apply irrational_sqrt_two.ne_rational m n
  apply (eq_div_iff (by exact_mod_cast hn0 : (n : ℝ) ≠ 0)).mpr
  exact_mod_cast he

variable {V J : Type*} [AddCommGroup V] [Module ℝ V] [Fintype J]

/-- The translates of one seed suffice. A fixed finite set of translation
vectors and their sums works even on unbounded sets of parameters. -/
theorem exists_orbit_peak (W : Type*) [Group W] [Fintype W] [MulAction W X]
    (A : Submodule ℂ (X → ℂ))
    (hmul : ∀ f ∈ A, ∀ h ∈ A, f * h ∈ A)
    (hconj : ∀ f ∈ A, (fun x => conj (f x)) ∈ A)
    (hbdd : ∀ f ∈ A, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B)
    (ℓ : X → V →ₗ[ℝ] ℂ) (e : J → V)
    (he : ∀ x y, (∀ j, ℓ x (e j) = ℓ y (e j)) → x = y)
    (g : X → ℂ)
    (ht : ∀ v : V, (fun x => ∑ w : W, g (w • x) * Complex.exp (ℓ (w • x) v)) ∈ A)
    (ν : X) (hg : g ν ≠ 0) :
    ∃ β : X → ℝ, (fun x => (β x : ℂ)) ∈ A ∧
      (∀ x, β x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, β x = 1 ↔ ∃ w : W, w • x = ν) := by
  classical
  let d : Option (J ⊕ J) → V :=
    fun i => i.elim 0 (Sum.elim e (fun j => (√2 : ℝ) • e j))
  let z (i : Option (J ⊕ J)) (x : X) := Complex.exp (ℓ x (d i))
  have hz (x y : X) (h : ∀ i, z i x = z i y) : x = y := by
    apply he
    intro j
    apply eq_of_exp_pair (h (some (.inl j)))
    simpa [z, d, Complex.real_smul] using h (some (.inr j))
  have hm (p) : orbitMoment W g z p ∈ A := by
    convert ht (∑ j ∈ p.2, d (p.1 j)) using 1
    ext x : 1
    simp only [orbitMoment, z, map_sum, Complex.exp_sum]
  obtain ⟨β, hβ, hbound, htarget⟩ := exists_peak A hmul hconj hm
    (fun p => hbdd _ (hm p)) ν (orbitMoment_nonzero W hz ν hg)
  exact ⟨β, hβ, hbound, fun x => (htarget x).trans (orbitMoment_fibre hz ν hg x)⟩

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
