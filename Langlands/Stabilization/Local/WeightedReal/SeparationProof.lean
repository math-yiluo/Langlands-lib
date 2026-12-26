import Langlands.Stabilization.Local.WeightedReal.LogIndependence
import Langlands.Stabilization.Local.WeightedReal.RayLimit
import Langlands.Stabilization.Local.WeightedReal.RayPolynomial

/-! # Separation in one class of real logarithmic germs -/

noncomputable section

open Filter Real Polynomial
open Langlands.Endoscopy.Weighted.LogGerm (Permitted)
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.Separation

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {s : ℝ}
  {n : ℕ} {J : Submodule ℤ (I → ℤ)}

private def groupValue (s : ℝ) (Y : EuclideanSpace ℝ I) (a : I → ℤ) : ℝ :=
  log |exp (pairing s a Y) - exp (-pairing s a Y)|

private def linearValue (s : ℝ) (Y : EuclideanSpace ℝ I) (a : I → ℤ) : ℝ :=
  log |2 * pairing s a Y|

/-- Keep one expression through both changes of variables. -/
private lemma presentation (hn : 0 < n) {v : EuclideanSpace ℝ I → ℂ}
    (hv : v ∈ representatives s S n J) :
    ∃ F : ((I → ℤ) → ℝ) → ℂ,
      F 0 = 0 ∧
      (∀ Y, F (groupValue s Y) = v Y) ∧
      (∀ Y, Regular s S Y → ∃ P : ℂ[X],
        RayPolynomial (fun t => v (exp (-t) • Y)) P ∧ P.eval 0 = F (linearValue s Y)) ∧
      (∀ (p a : (I → ℤ) → ℝ), (∀ α : Fin n → I → ℤ, Permitted S α →
          Function.Injective (p ∘ α)) →
        SquarefreeExpression (S.image p) (fun x => F (fun b => a b + x (p b)))) ∧
      ∀ x y, (∀ b, occurs S n J b → x b = y b) → F x = F y := by
  induction hv using Submodule.span_induction with
  | zero =>
    refine ⟨fun _ => 0, rfl, fun _ => rfl, fun _ _ => ⟨C 0, RayPolynomial.const 0, by simp⟩,
      fun _ _ _ => SquarefreeExpression.const 0, fun _ _ _ => rfl⟩
  | add _ _ _ _ h g =>
    obtain ⟨F, h0, hf, hp, hs, hd⟩ := h
    obtain ⟨G, g0, gf, gp, gs, gd⟩ := g
    refine ⟨fun x => F x + G x, by simp [h0, g0], fun Y => congrArg₂ (· + ·) (hf Y) (gf Y), ?_,
      fun p a hi => (hs p a hi).add (gs p a hi),
      fun x y he => congrArg₂ (· + ·) (hd x y he) (gd x y he)⟩
    intro Y hy
    obtain ⟨P, hP, he⟩ := hp Y hy
    obtain ⟨Q, hQ, ge⟩ := gp Y hy
    exact ⟨P + Q, hP.add hQ, by rw [eval_add, he, ge]⟩
  | smul c _ _ h =>
    obtain ⟨F, h0, hf, hp, hs, hd⟩ := h
    refine ⟨fun x => c * F x, by simp [h0], fun Y => congrArg (c * ·) (hf Y), ?_,
      fun p a hi => (hs p a hi).scale c,
      fun x y he => congrArg (c * ·) (hd x y he)⟩
    intro Y hy
    obtain ⟨P, hP, he⟩ := hp Y hy
    exact ⟨C c * P, (RayPolynomial.const c).mul hP, by rw [eval_mul, eval_C, he]⟩
  | mem _ h =>
    obtain ⟨α, ha, hj, rfl⟩ := h
    refine ⟨fun x => ∏ i, (x (α i) : ℂ), ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by simp)
    · intro Y hy
      let A := fun i => C (linearValue s Y (α i) : ℂ) - X
      refine ⟨∏ i, A i, ?_, by simp [A, eval_prod]⟩
      simp only [monomial, pairing_smul]
      exact RayPolynomial.prod Finset.univ
        (u := fun i t => (log |exp (exp (-t) * pairing s (α i) Y) -
          exp (-(exp (-t) * pairing s (α i) Y))| : ℂ))
        (A := A) (fun i _ => RayPolynomial.factor _ (hy _ (ha.1 i)))
    · intro p a hi
      exact SquarefreeExpression.shiftedProduct (p ∘ α) (a ∘ α)
        (fun i => Finset.mem_image_of_mem _ (ha.1 i)) (hi α ha)
    · intro x y he
      exact Finset.prod_congr rfl fun i _ => by rw [he _ ⟨α, ha, hj, i, rfl⟩]

private lemma linear_on_line {H W : EuclideanSpace ℝ I} (hw : Regular s S W) :
    ∀ᶠ t : ℝ in atTop, Regular s S (H + t • W) ∧ ∀ a ∈ S,
      linearValue s (H + t • W) a =
        linearValue s W a + SquarefreeExpression.logs t (pole s H W a) := by
  have ht : ∀ᶠ t : ℝ in atTop, ∀ a ∈ S, pole s H W a < t :=
    (eventually_all_finset S).mpr fun a _ => eventually_gt_atTop _
  filter_upwards [ht] with t ht
  have he (a) (ha : a ∈ S) : pairing s a (H + t • W) =
      pairing s a W * (t - pole s H W a) := by
    have hh : pairing s a (H + t • W) = pairing s a H + pairing s a (t • W) :=
      (rootForm s a).map_add _ _
    rw [hh, pairing_smul, pole]
    have := hw a ha
    field_simp
    ring
  constructor
  · intro a ha
    rw [he a ha]
    exact mul_ne_zero (hw a ha) (sub_pos.mpr (ht a ha)).ne'
  · intro a ha
    unfold linearValue SquarefreeExpression.logs
    rw [he a ha, ← mul_assoc, abs_mul, abs_of_pos (sub_pos.mpr (ht a ha)),
      log_mul (abs_pos.mpr (mul_ne_zero (by norm_num) (hw a ha))).ne'
        (sub_pos.mpr (ht a ha)).ne']

private lemma pairing_neg (s : ℝ) (a : I → ℤ) (Y : EuclideanSpace ℝ I) :
    pairing s (-a) Y = -pairing s a Y := by
  simp [pairing, Finset.sum_neg_distrib]

/-- MW V.2.3, including the scaled root systems. -/
theorem separation (I : Type) [Fintype I] (s : ℝ) (S : Finset (I → ℤ)) (n : ℕ) :
    SeparationStatement I s S n := by
  intro hs hS hn J _ u z hu hz
  obtain ⟨v, hv, he⟩ := hu
  obtain ⟨F, h0, hf, hray, hsq, hd⟩ := presentation hn hv
  have hlinear (Y) (hy : Regular s S Y) : F (linearValue s Y) = z := by
    obtain ⟨P, hp, heval⟩ := hray Y hy
    exact heval.symm.trans (hp.eval_zero (ray_limit hv he hz hy))
  obtain ⟨H, W, hw, hi, hsign⟩ := exists_separating_line hs hS n J
  let p := pole s H W
  let c := linearValue s W
  let G := fun x : ℝ → ℝ => F (fun a => c a + x (p a)) + -z
  have hg : SquarefreeExpression (S.image p) G :=
    (hsq p c hi).add (SquarefreeExpression.const (-z))
  have hcurve : ∀ᶠ t in atTop, G (SquarefreeExpression.logs t) = 0 := by
    filter_upwards [linear_on_line (H := H) hw] with t ht
    apply add_neg_eq_zero.mpr
    refine Eq.trans (hd _ (linearValue s (H + t • W)) ?_) (hlinear _ ht.1)
    rintro _ ⟨α, ha, _, i, rfl⟩
    exact (ht.2 _ (ha.1 i)).symm
  have heven (y : (I → ℤ) → ℝ) (hsym : ∀ a, y (-a) = y a) : F y = z := by
    classical
    let D := fun t => ∃ a, occurs S n J a ∧ p a = t
    let x := fun t => if h : D t then y h.choose - c h.choose else 0
    have hsub (a) (ha : occurs S n J a) : y a = c a + x (p a) := by
      have h : D (p a) := ⟨a, ha, rfl⟩
      simp only [x, dite_eq_left h]
      have hc (b) : c (-b) = c b := by simp [c, linearValue, pairing_neg]
      rcases hsign a h.choose ha h.choose_spec.1 h.choose_spec.2.symm with hh | hh
      · rw [hh]; ring
      · rw [hh, hsym, hc]; ring
    exact (hd y _ hsub).trans (add_neg_eq_zero.mp (hg.vanish_atTop hcurve x))
  have hz0 : z = 0 := (heven 0 (fun _ => rfl)).symm.trans h0
  have hv0 : v = 0 := by
    ext Y
    rw [← hf, heven, hz0]
    · rfl
    · intro a
      simp only [groupValue, pairing_neg, neg_neg, abs_sub_comm (exp (-pairing s a Y))]
  exact ⟨he.symm.trans (by rw [hv0, map_zero]), hz0⟩

end Langlands.Stabilization.Local.WeightedReal.Separation
