import Langlands.Stabilization.Local.AffineRational

/-! # Integral periods and change of the lattice point -/

noncomputable section
open Classical Complex
open scoped Real

namespace Langlands.Stabilization.Local.Spectral

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

private theorem split_period (μ : V →ₗ[ℝ] ℝ) (c : ℝ) :
    AffinePeriod Λ μ c ↔ μ ∈ periods Λ ∧ ∃ n : ℤ, c = n * (2 * π) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 0
    simp only [AddSubgroup.coe_zero, map_zero, zero_add] at hn
    refine ⟨fun x => ?_, n, hn⟩
    obtain ⟨m, hm⟩ := h x
    exact ⟨m - n, by rw [Int.cast_sub, sub_mul, ← hm, ← hn, add_sub_cancel_right]⟩
  · rintro ⟨h, n, rfl⟩ x
    obtain ⟨m, hm⟩ := h x
    exact ⟨m + n, by rw [hm, Int.cast_add, add_mul]⟩

/-- The scalar of the section depends only on the exponential tuple. -/
theorem sectionAt_point (x : Λ) (l : V →ₗ[ℝ] ℂ) :
    sectionAt x (point Λ l) = (point Λ l, scalar (-l x)) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Units.ext
  change exp (-((point Λ l).property.choose x)) = exp (-l x)
  rw [exp_neg, exp_neg]
  exact congrArg Inv.inv (congrFun (point Λ l).property.choose_spec x)

private theorem period : PeriodStatement.{u} := by
  intro V _ _ Λ
  refine ⟨split_period, ?_, ?_, sectionAt_point, ?_⟩
  · intro l m
    have eq : point Λ l = point Λ m ↔ ∀ x : Λ, exp (l x) = exp (m x) :=
      ⟨fun h x => congrArg (monomial x) h, fun h => Subtype.ext (funext h)⟩
    rw [eq]
    simp only [exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  · intro c d
    rw [Units.ext_iff]
    exact exp_eq_exp_iff_exp_sub_eq_one.trans Complex.exp_eq_one_iff
  · intro x μ hμ
    obtain ⟨n, hn⟩ := hμ x
    exact (split_period _ _).mpr ⟨hμ, -n, by rw [hn, Int.cast_neg, neg_mul]⟩

/-- Every lattice coordinate is a generator of the regular algebra. -/
theorem monomial_regular (x : Λ) : monomial x ∈ regular Λ :=
  Algebra.subset_adjoin ⟨x, rfl⟩

/-- Changing the lattice point multiplies the stripped function by a Laurent monomial. -/
theorem stripped_change (φ : AffineTorus Λ → ℂ) (x y : Λ) (p : AffineTorus Λ) :
    stripped φ y p = stripped φ x p * monomial (x - y) p.1 := by
  rcases p with ⟨⟨_, l, rfl⟩, z⟩
  change _ / ((z : ℂ) * exp (l y)) = _ / ((z : ℂ) * exp (l x)) * exp (l (↑(x - y) : V))
  rw [AddSubgroup.coe_sub, map_sub, exp_sub]
  field_simp [exp_ne_zero]

private theorem descends_change {D : Set (AffineTorus Λ)} {φ : AffineTorus Λ → ℂ}
    {x y : Λ} (h : DescendsOn D φ x) : DescendsOn D φ y := by
  intro p hp q hq he
  rw [stripped_change φ x y p, stripped_change φ x y q, h p hp q hq he, he]

private theorem section_value {φ : AffineTorus Λ → ℂ} {x : Λ}
    (h : DescendsOn Set.univ φ x) (t : Torus Λ) : coefficient φ x t = φ (sectionAt x t) := by
  rw [coefficient, h (t, 1) trivial (sectionAt x t) trivial rfl]
  rcases t with ⟨_, l, rfl⟩
  rw [show (⟨_, l, rfl⟩ : Torus Λ) = point Λ l from rfl, sectionAt_point]
  unfold stripped
  change _ / (exp (-l x) * exp (l x)) = _
  rw [← exp_add, neg_add_cancel, exp_zero, div_one]

private theorem polynomial_change {φ : AffineTorus Λ → ℂ} {x y : Λ}
    (h : IsPolynomialAt φ x) : IsPolynomialAt φ y := by
  have he : coefficient φ y = coefficient φ x * monomial (x - y) := funext fun t =>
    stripped_change φ x y (t, 1)
  exact ⟨descends_change h.1, he.symm ▸ (regular Λ).mul_mem h.2 (monomial_regular _)⟩

private theorem clears_change {φ : AffineTorus Λ → ℂ} {x y : Λ} {d : Torus Λ → ℂ}
    (h : ClearsAt φ x d) : ClearsAt φ y d := by
  obtain ⟨hh, hd, hn, f, hf, h⟩ := h
  refine ⟨descends_change hh, hd, hn, f * monomial (x - y),
    (regular Λ).mul_mem hf (monomial_regular _), fun t ht => ?_⟩
  rw [Pi.mul_apply, ← h t ht, mul_right_comm, coefficient, stripped_change φ x y (t, 1)]
  rfl

private theorem change_point : ChangePointStatement.{u, v} := by
  intro V _ _ Λ φ x y
  refine ⟨stripped_change φ x y, fun _ => ⟨descends_change, descends_change⟩,
    section_value, ⟨polynomial_change, polynomial_change⟩,
    fun _ => ⟨clears_change, clears_change⟩, ?_, ?_⟩
  · exact exists_congr fun _ => ⟨clears_change, clears_change⟩
  · intro ι coroot
    exact exists_congr fun _ => and_congr_right fun _ => ⟨clears_change, clears_change⟩

/-- The period and change-of-origin formulas of Mœglin–Waldspurger VIII.1.2. -/
theorem affineRational : AffineRationalStatement.{u, v} := ⟨period, change_point⟩

end Langlands.Stabilization.Local.Spectral
