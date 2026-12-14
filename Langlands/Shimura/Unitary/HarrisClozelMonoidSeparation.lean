import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

variable {ι W : Type*} {H : W → Type*} [∀ x, Monoid (H x)]
  (χ : ι → (x : W) → H x →* ℂ)

/-- Extend multiplicative local test values to complex linear combinations. -/
def linearTestCharacter (i : ι) (x : W) : MonoidAlgebra ℂ (H x) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (H x) (χ i x)

@[simp] theorem linearTestCharacter_of (i : ι) (x : W) (a : H x) :
    linearTestCharacter χ i x (MonoidAlgebra.of ℂ (H x) a) = χ i x a :=
  MonoidAlgebra.lift_of _ _

private theorem linearTest_bound (x : W) (hb : ∀ h : H x, ∃ C : ℝ, ∀ i, ‖χ i x h‖ ≤ C)
    (a : MonoidAlgebra ℂ (H x)) : ∃ C : ℝ, ∀ i, ‖linearTestCharacter χ i x a‖ ≤ C := by
  induction a using MonoidAlgebra.induction_on with
  | of h => simpa only [linearTestCharacter_of] using hb h
  | add a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun i => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hA i) (hB i))
  | smul z a ha =>
    obtain ⟨A, hA⟩ := ha
    refine ⟨‖z‖ * A, fun i => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hA i) (norm_nonneg _)

private theorem linearTest_conj (x : W)
    (hc : ∀ h : H x, ∃ k : H x, ∀ i, χ i x k = starRingEnd ℂ (χ i x h))
    (a : MonoidAlgebra ℂ (H x)) : ∃ b : MonoidAlgebra ℂ (H x), ∀ i,
      linearTestCharacter χ i x b = starRingEnd ℂ (linearTestCharacter χ i x a) := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    obtain ⟨k, hk⟩ := hc h
    exact ⟨MonoidAlgebra.of ℂ (H x) k, by simpa only [linearTestCharacter_of] using hk⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, fun i => by rw [map_add, hu, hv, map_add, map_add]⟩
  | smul z a ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨starRingEnd ℂ z • u, fun i => by simp only [map_smul, hu, smul_eq_mul, map_mul]⟩

private theorem linearTest_vanish (T : Finset W) (c : ι → ℂ)
    (h : ∀ f : (x : W) → H x, HasSum (fun i => c i * ∏ x ∈ T, χ i x (f x)) 0)
    (g : (x : W) → MonoidAlgebra ℂ (H x)) :
    HasSum (fun i => c i * ∏ x ∈ T, linearTestCharacter χ i x (g x)) 0 := by
  classical
  induction T using Finset.induction_on generalizing c with
  | empty => simpa using h 1
  | @insert x T hx ih =>
    have base (a : H x) (f : (y : W) → H y) :
        HasSum (fun i => (c i * χ i x a) * ∏ y ∈ T, χ i y (f y)) 0 := by
      have he (i : ι) : (∏ y ∈ T, χ i y (Function.update f x a y)) = ∏ y ∈ T, χ i y (f y) :=
        Finset.prod_congr rfl fun y hy => by
          rw [Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy))]
      simpa only [Finset.prod_insert hx, he, Function.update_self, mul_assoc] using
        h (Function.update f x a)
    let d (i : ι) := c i * ∏ y ∈ T, linearTestCharacter χ i y (g y)
    have he (a : MonoidAlgebra ℂ (H x)) :
        HasSum (fun i => d i * linearTestCharacter χ i x a) 0 := by
      induction a using MonoidAlgebra.induction_on with
      | of a =>
        simp only [linearTestCharacter_of, d, mul_right_comm (c _) _ (χ _ _ a)]
        exact ih (fun i => c i * χ i x a) (base a)
      | add a b ha hb => simpa only [map_add, mul_add, add_zero] using ha.add hb
      | smul z a ha =>
        simp only [map_smul, smul_eq_mul, mul_left_comm (d _) z]
        simpa only [mul_zero] using ha.mul_left z
    simp only [Finset.prod_insert hx, ← mul_assoc]
    simpa only [d, mul_right_comm] using he (g x)

/-- Finite product tests of bounded monoid characters, closed under simultaneous
conjugation, separate the character fibres of a summable family. -/
theorem monoidCharacterSeparation (c : ι → ℂ) (hc : Summable c)
    (hb : ∀ (x : W) (h : H x), ∃ C : ℝ, ∀ i, ‖χ i x h‖ ≤ C)
    (hs : ∀ (x : W) (h : H x), ∃ k : H x, ∀ i, χ i x k = starRingEnd ℂ (χ i x h))
    (hv : ∀ (T : Finset W) (f : (x : W) → H x),
      HasSum (fun i => c i * ∏ x ∈ T, χ i x (f x)) 0) (i₀ : ι) :
    HasSum (fun i : {i : ι // ∀ x, χ i x = χ i₀ x} => c i) 0 := by
  have h := TraceFormula.boundedCharacterSeparation ι W (fun x => MonoidAlgebra ℂ (H x))
    (linearTestCharacter χ) c hc (fun x => linearTest_bound χ x (hb x))
    (fun x => linearTest_conj χ x (hs x)) (fun T => linearTest_vanish χ T c (hv T)) i₀
  have hf : (fun i => ∀ x, linearTestCharacter χ i x = linearTestCharacter χ i₀ x) =
      (fun i => ∀ x, χ i x = χ i₀ x) := by
    funext i
    exact propext (forall_congr' fun x => (MonoidAlgebra.lift ℂ ℂ (H x)).injective.eq_iff)
  rw [hf] at h
  exact h

variable {κ : Type*} (ψ : κ → (x : W) → H x →* ℂ)

/-- Compare the two sums on a prescribed character fibre. A constant trace
multiplier can be absorbed into the coefficients on one side. -/
theorem monoidFibreComparison (a : ι → ℂ) (b : κ → ℂ)
    (hb : ∀ (x : W) (h : H x), ∃ C : ℝ, (∀ i, ‖χ i x h‖ ≤ C) ∧ ∀ j, ‖ψ j x h‖ ≤ C)
    (hs : ∀ (x : W) (h : H x), ∃ k : H x,
      (∀ i, χ i x k = starRingEnd ℂ (χ i x h)) ∧ ∀ j, ψ j x k = starRingEnd ℂ (ψ j x h))
    (he : ∀ (T : Finset W) (f : (x : W) → H x), ∃ z : ℂ,
      HasSum (fun i => a i * ∏ x ∈ T, χ i x (f x)) z ∧
      HasSum (fun j => b j * ∏ x ∈ T, ψ j x (f x)) z)
    (i₀ : ι) {s : ℂ} (ha : HasSum (fun i : {i // ∀ x, χ i x = χ i₀ x} => a i) s) :
    HasSum (fun j : {j // ∀ x, ψ j x = χ i₀ x} => b j) s := by
  let θ := Sum.elim χ ψ
  let c := Sum.elim a (-b)
  have hv (T : Finset W) (f : (x : W) → H x) :
      HasSum (fun k => c k * ∏ x ∈ T, θ k x (f x)) 0 := by
    obtain ⟨z, h₁, h₂⟩ := he T f
    rw [← add_neg_cancel z]
    refine HasSum.sum h₁ ?_
    simpa only [Function.comp_def, c, θ, Sum.elim_inr, Pi.neg_apply, neg_mul] using h₂.neg
  have hc : Summable c := by simpa using (hv ∅ 1).summable
  have hθ := monoidCharacterSeparation θ c hc (by
    intro x h
    obtain ⟨C, h₁, h₂⟩ := hb x h
    exact ⟨C, Sum.rec h₁ h₂⟩) (by
    intro x h
    obtain ⟨k, h₁, h₂⟩ := hs x h
    exact ⟨k, Sum.rec h₁ h₂⟩) hv (.inl i₀)
  let F := fun k => ∀ x, θ k x = χ i₀ x
  let e := Equiv.subtypeSum (p := F)
  let d := fun k : Subtype F => c k.val
  have hzero : HasSum (d ∘ e.symm) 0 := (e.symm.hasSum_iff (f := d)).mpr hθ
  obtain ⟨_, _, h₂⟩ := he ∅ 1
  have hbs : Summable b := by simpa using h₂.summable
  have ht := (hbs.subtype {j | ∀ x, ψ j x = χ i₀ x}).hasSum
  have heq := (HasSum.sum (f := d ∘ e.symm) ha ht.neg).unique hzero
  rw [← sub_eq_add_neg, sub_eq_zero] at heq
  rw [heq]
  exact ht

end Langlands.Shimura.HarrisClozel
