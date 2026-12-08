import Langlands.Representation.RealReductive.SmoothInduction
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # The mixed-derivative Schwartz space of a finite central cover -/

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive MeasureTheory

universe uA uG uCover

variable {𝔸 : Type uA} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {Gcov : Type uCover} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
  (p : Gcov →* G)

/-- The algebraic scale pulled back from the linear real reductive group. -/
def coverAlgebraicScale (g : Gcov) : ℝ :=
  letI := RealReductive.moduleNormedRing 𝔸
  let a := R.toUnits (p g)
  max 1 (max ‖(a : 𝔸)‖ ‖(a⁻¹ : 𝔸ˣ).val‖)

/-- The lifted left and right directions in the product group acting on functions. -/
def coverLeftRightOneParameter :
    R.lieAlgebra ⊕ R.lieAlgebra → Multiplicative ℝ →* (Gcov × Gcov)
  | Sum.inl X => (MonoidHom.inl Gcov Gcov).comp (R.coverOneParameter p X)
  | Sum.inr X => (MonoidHom.inr Gcov Gcov).comp (R.coverOneParameter p X)

/-- At the pair `(x,y)` the regular action evaluates `f` at `x⁻¹ y`. -/
def coverLeftRightOrbit (f : Gcov → ℂ) (xy : Gcov × Gcov) : ℂ :=
  f (xy.1⁻¹ * xy.2)

/-- The weight of order `m` times the derivative function restricted to `(1,g)`. -/
def coverWeightedDerivative (m : ℕ) : (Gcov × Gcov → ℂ) →ₗ[ℂ] (Gcov → ℂ) where
  toFun D g := (coverAlgebraicScale R p g : ℂ)^m * D (1, g)
  map_add' D D' := by
    funext g
    exact mul_add _ _ _
  map_smul' c D := by
    funext g
    exact mul_left_comm _ _ _

variable [MeasurableSpace Gcov] (μ : Measure Gcov)

/-- Smooth complex functions whose mixed left and right derivatives are integrable
against every nonnegative integral power of the lifted algebraic scale. -/
def CoverSchwartzSpace : Submodule ℂ (Gcov → ℂ) where
  carrier := {f | ∃ D : List (R.lieAlgebra ⊕ R.lieAlgebra) → Gcov × Gcov → ℂ,
    D [] = coverLeftRightOrbit f ∧ (∀ w, Continuous (D w)) ∧
      (∀ i w xy, HasDerivAt
        (fun t : ℝ => D w (xy * coverLeftRightOneParameter R p i (Multiplicative.ofAdd t)))
        (D (i :: w) xy) 0) ∧
      ∀ w m, MemLp (coverWeightedDerivative R p m (D w)) 1 μ}
  zero_mem' := by
    refine ⟨fun _ _ => 0, rfl, fun _ => continuous_const, fun _ _ _ => hasDerivAt_const _ _, ?_⟩
    intro w m
    change MemLp (coverWeightedDerivative R p m 0) 1 μ
    rw [map_zero]
    exact MemLp.zero
  add_mem' {f g} hf hg := by
    obtain ⟨D, h₀, hc, hd, hL⟩ := hf
    obtain ⟨D', h₀', hc', hd', hL'⟩ := hg
    refine ⟨fun w => D w + D' w, ?_, fun w => (hc w).add (hc' w),
      fun i w xy => (hd i w xy).add (hd' i w xy), ?_⟩
    · change D [] + D' [] = _
      rw [h₀, h₀']
      rfl
    · intro w m
      change MemLp (coverWeightedDerivative R p m (D w + D' w)) 1 μ
      rw [map_add]
      exact (hL w m).add (hL' w m)
  smul_mem' c f hf := by
    obtain ⟨D, h₀, hc, hd, hL⟩ := hf
    refine ⟨fun w => c • D w, ?_, fun w => (hc w).const_smul c,
      fun i w xy => (hd i w xy).const_smul c, ?_⟩
    · change c • D [] = _
      rw [h₀]
      rfl
    · intro w m
      change MemLp (coverWeightedDerivative R p m (c • D w)) 1 μ
      rw [map_smul]
      exact (hL w m).const_smul c

/-- The weighted mixed derivative, viewed in `L¹` for the Schwartz topology. -/
def coverSchwartzDerivative (w : List (R.lieAlgebra ⊕ R.lieAlgebra)) (m : ℕ)
    (f : CoverSchwartzSpace R p μ) : Lp ℂ 1 μ :=
  let D := iteratedRightDerivative (coverLeftRightOneParameter R p) w (coverLeftRightOrbit f.val)
  MemLp.toLp (coverWeightedDerivative R p m D) (by
    obtain ⟨D', h₀, _, hd, hL⟩ := f.property
    have h : ∀ w, iteratedRightDerivative (coverLeftRightOneParameter R p) w
        (coverLeftRightOrbit f.val) = D' w := by
      intro w
      induction w with
      | nil => exact h₀.symm
      | cons i w ih =>
        rw [iteratedRightDerivative, ih]
        funext xy
        exact (hd i w xy).deriv
    rw [show D = D' w from h w]
    exact hL w m)

/-- The topology of all weighted mixed-derivative `L¹` seminorms. -/
instance : TopologicalSpace (CoverSchwartzSpace R p μ) :=
  ⨅ w : List (R.lieAlgebra ⊕ R.lieAlgebra), ⨅ m : ℕ,
    TopologicalSpace.induced (coverSchwartzDerivative R p μ w m) inferInstance

end Langlands.Archimedean
