import Langlands.AbelianScheme.Tate.FullIsogenyImages

/-! # Torsion-coordinate division for multiplicatively closed Tate indices -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.Tate

universe u

variable {P : ℕ → Prop} (hMul : ∀ ⦃i j⦄, P i → P j → P (i * j))

/-- Multiply two positive levels in a multiplicatively closed indexing system. -/
def indexProduct (i j : Index P) : Index P :=
  ⟨i.val * j.val, Nat.mul_pos i.property.1 j.property.1, hMul i.property.2 j.property.2⟩

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S)

include hMul in
/-- Multiplication by a selected level is injective on the coherent Tate families. -/
theorem integral_nsmul_injective (n : Index P) :
    Function.Injective (fun x : Integral G T P => n.val • x) := by
  intro x y he
  apply Subtype.ext
  funext i
  let k := indexProduct hMul i n
  have hx := congrArg (evaluation G T P k) he
  rw [map_nsmul, map_nsmul] at hx
  apply toSection_injective G T i.val
  change toSection G T i.val (evaluation G T P i x) =
    toSection G T i.val (evaluation G T P i y)
  have hik : i.val ∣ k.val := dvd_mul_right _ _
  rw [← evaluation_transition G T P i k hik x, ← evaluation_transition G T P i k hik y,
    toSection_transition, toSection_transition]
  change (i.val * n.val / i.val) • toSection G T k.val (evaluation G T P k x) =
    (i.val * n.val / i.val) • toSection G T k.val (evaluation G T P k y)
  rw [Nat.mul_div_cancel_left _ i.property.1]
  simpa only [map_nsmul] using congrArg (toSection G T k.val) hx

include hMul in
/-- A coherent family vanishing at a selected level is divisible by that level in the same system. -/
theorem integral_exists_nsmul_of_evaluation_eq_zero
    (n : Index P) (x : Integral G T P) (hx : evaluation G T P n x = 0) :
    ∃ y : Integral G T P, n.val • y = x := by
  let k := indexProduct hMul n
  have hmem (i : Index P) :
      (Additive.toMul (x.val (k i))).val ∈ levelGroup G T i.val := by
    have hi := evaluation_transition G T P n (k i) (dvd_mul_right n.val i.val) x
    rw [hx] at hi
    have hi' := congrArg (toSection G T n.val) hi
    rw [toSection_transition, map_zero] at hi'
    change (n.val * i.val / n.val) • toSection G T (k i).val (x.val (k i)) = 0 at hi'
    rw [Nat.mul_div_cancel_left _ n.property.1] at hi'
    exact (mem_levelGroup G T i.val _).mpr hi'
  let y : Integral G T P := ⟨fun i => Additive.ofMul ⟨(Additive.toMul (x.val (k i))).val, hmem i⟩,
    by
      intro i j hij
      apply toSection_injective G T i.val
      have h := congrArg (toSection G T (k i).val)
        (x.property (k i) (k j) (Nat.mul_dvd_mul_left n.val hij))
      rw [toSection_transition] at h
      change (n.val * j.val / (n.val * i.val)) •
        toSection G T (k j).val (x.val (k j)) = toSection G T (k i).val (x.val (k i)) at h
      rw [Nat.mul_div_mul_left _ _ n.property.1] at h
      exact h⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  funext i
  apply toSection_injective G T i.val
  have h := congrArg (toSection G T i.val)
    (x.property i (k i) (dvd_mul_left i.val n.val))
  rw [toSection_transition] at h
  change (n.val * i.val / i.val) • toSection G T (k i).val (x.val (k i)) =
    toSection G T i.val (x.val i) at h
  rw [Nat.mul_div_cancel _ i.property.1] at h
  exact h

variable {G} {H : Grp (Over S)} [IsCommMonObj H.X]

include hMul in
/-- A reverse multiplication factorization has image detected by one torsion coordinate. -/
theorem integral_exists_map_reverse_iff
    (n : Index P) (f : G ⟶ H) (r : H ⟶ G)
    (hfr : f ≫ r = multiplication G (n.val : ℤ))
    (hrf : r ≫ f = multiplication H (n.val : ℤ))
    (x : Integral G T P) :
    (∃ y : Integral H T P, map T P r y = x) ↔
      levelMap T f n.val (evaluation G T P n x) = 0 := by
  have h₁ (x : Integral G T P) : map T P r (map T P f x) = n.val • x := by
    change (map T P r).comp (map T P f) x = _
    rw [← map_comp, hfr, map_multiplication_apply]
  have h₂ (y : Integral H T P) : map T P f (map T P r y) = n.val • y := by
    change (map T P f).comp (map T P r) y = _
    rw [← map_comp, hrf, map_multiplication_apply]
  change (∃ y : Integral H T P, map T P r y = x) ↔
    evaluation H T P n (map T P f x) = 0
  constructor
  · rintro ⟨y, rfl⟩
    rw [h₂, map_nsmul]
    exact level_nsmul_eq_zero H T n.val _
  · intro hx
    obtain ⟨y, hy⟩ := integral_exists_nsmul_of_evaluation_eq_zero hMul H T n _ hx
    refine ⟨y, integral_nsmul_injective hMul G T n ?_⟩
    change n.val • map T P r y = n.val • x
    rw [← map_nsmul, hy, h₁]

#print axioms integral_nsmul_injective
#print axioms integral_exists_nsmul_of_evaluation_eq_zero
#print axioms integral_exists_map_reverse_iff

end Langlands.GroupScheme.Tate
