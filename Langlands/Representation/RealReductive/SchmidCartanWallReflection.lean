import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # The Weyl orbit over a Cartan wall -/

noncomputable section

set_option autoImplicit false

open Submodule
open scoped RealInnerProductSpace

namespace Langlands.RealReductive

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The imaginary linear form attached to `x` and restricted to the wall normal to `γ`. -/
def schmidCartanWallWeight (γ x : E) : (ℝ ∙ γ)ᗮ →ₗ[ℝ] ℂ :=
  ((innerₗ E x).comp (ℝ ∙ γ)ᗮ.subtype).smulRight Complex.I

private theorem wallWeight_eq_iff_sub_mem (γ x y : E) :
    schmidCartanWallWeight γ x = schmidCartanWallWeight γ y ↔ x - y ∈ ℝ ∙ γ := by
  have hline : x - y ∈ (ℝ ∙ γ)ᗮᗮ ↔ x - y ∈ ℝ ∙ γ := by
    rw [Submodule.orthogonal_orthogonal]
  rw [← hline, Submodule.mem_orthogonal']
  constructor
  · intro h z hz
    rw [inner_sub_left, sub_eq_zero]
    have him := congrArg (fun p : (ℝ ∙ γ)ᗮ →ₗ[ℝ] ℂ => (p ⟨z, hz⟩).im) h
    simpa [schmidCartanWallWeight, Complex.real_smul, Complex.mul_im] using him
  · intro h
    apply LinearMap.ext
    intro z
    have hz := h (z : E) z.property
    rw [inner_sub_left, sub_eq_zero] at hz
    simp [schmidCartanWallWeight, hz]

/-- In an injectively indexed Weyl orbit, a wall fiber consists of an index and its
image under the wall reflection. -/
theorem schmidCartanWallWeight_eq_iff
    (γ : E) (orbit : W → E) (s : Equiv.Perm W)
    (hinj : Function.Injective orbit) (hnorm : ∀ j k, ‖orbit k‖ = ‖orbit j‖)
    (hreflect : ∀ j, orbit (s j) = (ℝ ∙ γ)ᗮ.reflection (orbit j)) (j k : W) :
    schmidCartanWallWeight γ (orbit k) = schmidCartanWallWeight γ (orbit j) ↔
      k = j ∨ k = s j := by
  rw [wallWeight_eq_iff_sub_mem]
  constructor
  · intro h
    by_cases hkj : k = j
    · exact Or.inl hkj
    · right
      apply hinj
      have hnormal := (ℝ ∙ γ).neg_mem h
      rw [neg_sub] at hnormal
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hnormal
      have ha₀ : a ≠ 0 := by
        intro hzero
        exact hkj (hinj (sub_eq_zero.mp (by simpa [hzero] using ha.symm)).symm)
      have hspan : ℝ ∙ (orbit j - orbit k) = ℝ ∙ γ := by
        rw [← ha, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha₀)]
      have reflection_congr {K L : Submodule ℝ E}
          [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
          K.reflection = L.reflection := by
        subst L
        rfl
      have hreflection := reflection_congr
        (congrArg (Submodule.orthogonal : Submodule ℝ E → Submodule ℝ E) hspan)
      rw [hreflect, ← hreflection]
      exact (Submodule.reflection_sub (hnorm j k).symm).symm
  · rintro (rfl | rfl)
    · simp
    · rw [hreflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply]
      have hp : (ℝ ∙ γ).starProjection (orbit j) ∈ ℝ ∙ γ :=
        ((ℝ ∙ γ).orthogonalProjectionOnto (orbit j)).property
      convert (ℝ ∙ γ).neg_mem ((ℝ ∙ γ).nsmul_mem hp 2) using 1
      abel

end Langlands.RealReductive
