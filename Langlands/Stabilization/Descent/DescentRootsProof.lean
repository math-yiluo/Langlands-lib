import Langlands.Stabilization.Descent.DescentRoots
import Mathlib.Tactic.Ring

/-! # The regular principal limit and cancellation at both exceptional arguments -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global HeckeFunctionalEquation Filter Topology
open scoped Classical

universe u
variable {X : Type u} {l : Filter X}

private theorem principal_limit {K : Type} [Field K] [NumberField K]
    (χ : HeckeCharacter K) (f : X → Ideles K) (c : K) (h : PrincipalLimits l χ f c) :
    Tendsto (fun x => χ.onIdeles (f x)) l (𝓝 1) := by
  obtain ⟨b, S, _, hχ, hb, hs, hi, hf⟩ := h
  have hi' := tendsto_finsetProd (f := fun w x => χ.infiniteComponent w
    (infiniteIdeleProjection K w (f x))) Finset.univ (fun w _ => hi w)
  have hf' := tendsto_finsetProd (f := fun w x => χ.finiteComponent w
    (finiteIdeleProjection K w (f x))) S hf
  have ht := hi'.mul hf'
  rw [diagonal_multiplicative_product χ b S hχ hb] at ht
  apply ht.congr'
  filter_upwards [hs] with x hx using (multiplicative_product χ (f x) S hχ hx).symm

private theorem test_ratio (p q : Prop) [Decidable p] [Decidable q] (f : X → ℂˣ)
    (h : (p ↔ q) ∨ Tendsto f l (𝓝 1)) :
    Tendsto (fun x => (if p then f x else 1) / (if q then f x else 1)) l (𝓝 1) := by
  rcases h with h | h
  · by_cases hp : p <;> simp only [← h, hp, ↓reduceIte, div_self'] <;> exact tendsto_const_nhds
  · have ht (r : Prop) [Decidable r] : Tendsto (fun x => if r then f x else 1) l (𝓝 1) := by
      by_cases hr : r
      · simpa only [ite_eq_left hr] using h
      · simp only [ite_eq_right hr]
        exact tendsto_const_nhds
    simpa only [div_self'] using (ht p).div' (ht q)

private theorem orbit_limit (R : ComparisonRoot l) :
    Tendsto (fun x => R.factor R.s' x / R.factor R.s x) l (𝓝 1) := by
  have hm := test_ratio (l := l) ((if R.two then R.s' ^ 2 else R.s') ≠ 1)
    ((if R.two then R.s ^ 2 else R.s) ≠ 1) (fun x => R.χ.onIdeles (R.minus x)) (by
      by_cases hz : R.z.val = 1
      · left
        by_cases ht : R.two
        · simp only [ite_eq_left ht, R.square_match ht hz]
        · simp only [ite_eq_right ht, R.one_match ht hz]
      · exact Or.inr (principal_limit _ _ _ (R.minus_limit hz)))
  have hp := test_ratio (l := l) (R.two ∧ R.s' ≠ 1) (R.two ∧ R.s ≠ 1)
    (fun x => R.χ.onIdeles (R.plus x)) (by
      by_cases ht : R.two
      · by_cases hz : R.z.val = -1
        · exact Or.inl (by rw [R.negative_match ht hz])
        · exact Or.inr (principal_limit _ _ _ (R.plus_limit ht hz))
      · exact Or.inl (by simp [ht]))
  simpa only [ComparisonRoot.factor, Ne, ite_not, div_mul_div_comm, one_mul] using hm.mul hp

/-- MW VII.6.9 (4), conditional on the local comparison data. -/
theorem descentRoots : DescentRootsStatement.{u} := by
  intro X l
  refine ⟨fun χ f c h => principal_limit χ f c h, ?_⟩
  intro J _ r
  refine ⟨fun i => ⟨?_, orbit_limit _⟩, ?_⟩
  · intro ht
    filter_upwards [(r i).minus_eq, (r i).plus_eq ht] with x hm hp
    rw [Units.val_mul, mul_right_comm, hm, hp]
    ring
  · have h := tendsto_finsetProd (a := fun _ : J => (1 : ℂˣ))
      (f := fun i x => (r i).factor (r i).s' x / (r i).factor (r i).s x)
      Finset.univ (fun i _ => orbit_limit (r i))
    simpa only [Finset.prod_div_distrib, Finset.prod_const_one] using h

end Langlands.Stabilization.Descent
