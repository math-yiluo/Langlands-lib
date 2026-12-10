import Langlands.Algebra.HarishChandra.RankOneInvariantPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial evaluation on a rank-one slice
-/

namespace Langlands.Algebra.HarishChandra.RankOneSlice

open MvPolynomial

noncomputable section

variable {ι k A B : Type*} [Fintype ι] [CommRing k] [CommRing A] [CommRing B]

/-- A linear form in coordinates, extended along `f`. -/
def linearForm (f : k →+* A) (l : ι → k) : (ι → A) →ₗ[A] A :=
  ∑ i, f (l i) • LinearMap.proj i

theorem linearForm_apply (f : k →+* A) (l : ι → k) (x : ι → A) :
    linearForm f l x = ∑ i, f (l i) * x i := by
  simp [linearForm, smul_eq_mul]

theorem map_linearForm (g : A →+* B) (f : k →+* A) (l : ι → k) (x : ι → A) :
    g (linearForm f l x) = linearForm (g.comp f) l (g ∘ x) := by
  simp only [linearForm_apply, map_sum, map_mul, RingHom.comp_apply, Function.comp_apply]

/-- In coordinates the reflection subtracts the root value times the coroot. -/
def reflection (f : k →+* A) (l h : ι → k) (x : ι → A) : ι → A :=
  x - linearForm f l x • (f ∘ h)

theorem map_reflection (g : A →+* B) (f : k →+* A) (l h : ι → k) (x : ι → A) :
    g ∘ reflection f l h x = reflection (g.comp f) l h (g ∘ x) := by
  funext i
  simp [reflection, map_linearForm, smul_eq_mul]

private theorem eval₂_reflection_substitution (q : MvPolynomial ι k) (l h : ι → k)
    (f : k →+* A) (x : ι → A) :
    (q.eval₂ (C : k →+* MvPolynomial ι k) (reflection C l h X)).eval₂ f x =
      q.eval₂ f (reflection f l h x) := by
  change (eval₂Hom f x) (q.eval₂ C (reflection C l h X)) = _
  rw [hom_eval₂]
  change q.eval₂ ((eval₂Hom f x).comp C) (eval₂Hom f x ∘ reflection C l h X) = _
  rw [map_reflection]
  have hc : (eval₂Hom f x).comp C = f := RingHom.ext fun c => eval₂Hom_C _ _ _
  have hx : eval₂Hom f x ∘ X = x := funext fun i => eval₂Hom_X' _ _ _
  rw [hc, hx]

variable {l h : ι → k} {q : MvPolynomial ι k}

/-- Reflection invariance on ground-field points is a polynomial identity
and hence holds after any coefficient extension. -/
theorem eval₂_reflection [IsDomain k] [Infinite k]
    (hq : ∀ x : ι → k, q.eval (reflection (RingHom.id k) l h x) = q.eval x)
    (f : k →+* A) (x : ι → A) : q.eval₂ f (reflection f l h x) = q.eval₂ f x := by
  have he : q.eval₂ (C : k →+* MvPolynomial ι k) (reflection C l h X) = q := by
    apply MvPolynomial.funext
    intro y
    exact (eval₂_reflection_substitution q l h (RingHom.id k) y).trans (hq y)
  rw [← eval₂_reflection_substitution, he]

/-- The polynomial obtained by evaluating `q` on the line through `x` in
the coroot direction. -/
def linePolynomial (q : MvPolynomial ι k) (f : k →+* A) (x : ι → A) (h : ι → k) :
    Polynomial A :=
  q.eval₂ (Polynomial.C.comp f)
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (f (h i)))

omit [Fintype ι] in
theorem eval_linePolynomial (q : MvPolynomial ι k) (f : k →+* A) (x : ι → A)
    (h : ι → k) (r : A) :
    (linePolynomial q f x h).eval r = q.eval₂ f (fun i => x i + r * f (h i)) := by
  change (Polynomial.evalRingHom r) (q.eval₂ _ _) = _
  rw [hom_eval₂]
  have hc : (Polynomial.evalRingHom r).comp (Polynomial.C.comp f) = f := by
    apply RingHom.ext
    intro c
    exact Polynomial.eval_C
  rw [hc]
  simp only [map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

omit [Fintype ι] in
theorem map_linePolynomial (q : MvPolynomial ι k) (g : A →+* B) (f : k →+* A)
    (x : ι → A) (h : ι → k) :
    (linePolynomial q f x h).map g = linePolynomial q (g.comp f) (g ∘ x) h := by
  change (Polynomial.mapRingHom g) (q.eval₂ _ _) = q.eval₂ _ _
  rw [hom_eval₂]
  have hc : (Polynomial.mapRingHom g).comp (Polynomial.C.comp f) =
      Polynomial.C.comp (g.comp f) := by
    apply RingHom.ext
    intro c
    change (Polynomial.C (f c)).map g = Polynomial.C (g (f c))
    simp
  rw [hc]
  simp

/-- The restriction to a coroot line based in its reflection hyperplane is
even in the line parameter. -/
theorem linePolynomial_comp_neg_X [IsDomain k] [Infinite k]
    (hq : ∀ x : ι → k, q.eval (reflection (RingHom.id k) l h x) = q.eval x)
    (hc : linearForm (RingHom.id k) l h = 2)
    (f : k →+* A) (x : ι → A) (hx : linearForm f l x = 0) :
    (linePolynomial q f x h).comp (-Polynomial.X) = linePolynomial q f x h := by
  let y (i : ι) : Polynomial A :=
    Polynomial.C (x i) + Polynomial.X * Polynomial.C (f (h i))
  have hy : linearForm (Polynomial.C.comp f) l y = 2 * Polynomial.X := by
    have hx' : linearForm (Polynomial.C.comp f) l (Polynomial.C ∘ x) = 0 := by
      rw [← map_linearForm (Polynomial.C : A →+* Polynomial A) f l x, hx, map_zero]
    have hh : linearForm (Polynomial.C.comp f) l ((Polynomial.C.comp f) ∘ h) =
        (2 : Polynomial A) := by
      simpa only [RingHom.comp_id, hc, map_ofNat] using
        (map_linearForm (Polynomial.C.comp f) (RingHom.id k) l h).symm
    change linearForm (Polynomial.C.comp f) l
      ((Polynomial.C ∘ x) + (Polynomial.X : Polynomial A) • ((Polynomial.C.comp f) ∘ h)) = _
    rw [map_add, map_smul, hx', zero_add, hh]
    exact mul_comm _ _
  let s := Polynomial.compRingHom (-Polynomial.X : Polynomial A)
  have hline : s ∘ y = reflection (Polynomial.C.comp f) l h y := by
    funext i
    simp only [s, y, Function.comp_apply, map_add, map_mul,
      Polynomial.coe_compRingHom_apply, Polynomial.C_comp, Polynomial.X_comp]
    change _ = y i - linearForm (Polynomial.C.comp f) l y * Polynomial.C (f (h i))
    rw [hy]
    dsimp [y]
    ring
  have hcoeff : s.comp (Polynomial.C.comp f) = Polynomial.C.comp f := by
    apply RingHom.ext
    intro c
    exact Polynomial.C_comp
  change s (q.eval₂ (Polynomial.C.comp f) y) = q.eval₂ (Polynomial.C.comp f) y
  rw [hom_eval₂, hcoeff]
  change q.eval₂ _ (s ∘ y) = _
  rw [hline, eval₂_reflection hq]

/-- The value on the rank-one slice is obtained by replacing the square of
the line parameter by the rank-one quadratic invariant. -/
def value (q : MvPolynomial ι k) (f : k →+* A) (x : ι → A) (h : ι → k)
    (s b c : A) : A :=
  (Polynomial.contract 2 (linePolynomial q f x h)).eval (s ^ 2 + b * c)

/-- After coefficient extension, any Cartan parameter with the same square
gives the rank-one slice value. -/
theorem map_value [IsDomain k] [Infinite k] [IsDomain B] [CharZero B]
    (hq : ∀ x : ι → k, q.eval (reflection (RingHom.id k) l h x) = q.eval x)
    (hc : linearForm (RingHom.id k) l h = 2)
    (g : A →+* B) (f : k →+* A) (x : ι → A) (hx : linearForm f l x = 0)
    (s b c : A) (r : B) (hr : r ^ 2 = g (s ^ 2 + b * c)) :
    g (value q f x h s b c) = q.eval₂ (g.comp f) (fun i => g (x i) + r * g (f (h i))) := by
  have hx' : linearForm (g.comp f) l (g ∘ x) = 0 := by
    rw [← map_linearForm, hx, map_zero]
  have he := expand_two_contract_of_comp_neg_X
    (linePolynomial_comp_neg_X hq hc (g.comp f) (g ∘ x) hx')
  rw [value, ← Polynomial.eval_map_apply, Polynomial.map_contract (by decide : 2 ≠ 0),
    map_linePolynomial, ← hr, ← Polynomial.expand_eval, he, eval_linePolynomial]
  rfl

end
end Langlands.Algebra.HarishChandra.RankOneSlice
