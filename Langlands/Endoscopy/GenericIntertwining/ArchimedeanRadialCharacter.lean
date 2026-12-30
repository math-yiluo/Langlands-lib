import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitCharacter
import Langlands.LocalFactor.ArchimedeanRestriction
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Radial part of a split adjoint character -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned LiftScalar ClassicalAdjoint
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open scoped Classical

namespace ArchimedeanClassical.RelativeGrading

open ArchimedeanFactors

/-- The restriction of a scalar function to the positive real subgroup is trivial. -/
def TrivialOnRadii (f : ComplexWeil → ℂ) : Prop :=
  ∀ z : ComplexWeil, (z : ℂ) = (‖(z : ℂ)‖ : ℂ) → f z = 1

theorem exponent_zero_iff (χ : ComplexCharacterData) :
    χ.exponent = 0 ↔ ∀ z : ComplexWeil, (z : ℂ) = (‖(z : ℂ)‖ : ℂ) →
      (χ.character z : ℂ) = 1 := by
  constructor
  · intro h z hz
    rw [χ.character_eq, ← hz, div_self z.ne_zero, one_zpow, h, mul_zero,
      Complex.cpow_zero, one_mul]
  · intro h
    have he : (fun t : ℝ => Complex.exp ((t : ℂ) * (2 * χ.exponent))) =
        fun _ => (1 : ℂ) := by
      funext t
      have ht : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
      let z : ComplexWeil := Units.mk0 _ ht
      have hz : ‖(z : ℂ)‖ = Real.exp t := by
        change ‖(Real.exp t : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      have hv := h z (by rw [hz]; rfl)
      rw [χ.character_eq, hz, show (z : ℂ) = Real.exp t by rfl, div_self ht, one_zpow,
        one_mul, Complex.cpow_def_of_ne_zero ht, ← Complex.ofReal_log (Real.exp_pos t).le,
        Real.log_exp] at hv
      exact hv
    have hd := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (2 * χ.exponent)).cexp
    rw [he] at hd
    have hzero : 2 * χ.exponent = 0 := by
      simpa using hd.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
    exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

variable {k : Kind} {n : ℕ} {L : Levi k n} {P : Path (Weight n)} {α : Lattice n}
  (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L) (ht : Twist.split.Fits L)
  (h : L.splitCenter = ⊤) (hα : α ∈ positive k n) (hβ : restrict L α ∈ P.P₁)

include h hα hβ in
theorem complex_radial (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
    (hφ : φ.Bounded) {χ : ComplexCharacterData} {hχ : χ.exponent.re = 0}
    (hc : complexModelAt hL h₁ ht φ hφ (restrict L α) = ComplexBlocks.singleCharacter χ hχ) :
    χ.exponent = 0 ↔ TrivialOnRadii (φ.rootValue α) := by
  unfold TrivialOnRadii
  rw [exponent_zero_iff]
  simp only [complex_character hL h₁ ht h hα hβ φ hφ hc]

include h hα hβ in
theorem real_radial (φ : ClassicalAdjoint.Parameter L .split component)
    (hφ : φ.Bounded) {χ : RealCharacterData} {hχ : χ.exponent.re = 0}
    (hc : realModelAt hL h₁ ht φ hφ (restrict L α) = RealBlocks.singleCharacter χ hχ) :
    χ.exponent = 0 ↔ TrivialOnRadii (fun z => φ.rootValue α (RealWeil.ofComplex z)) := by
  unfold TrivialOnRadii
  rw [← χ.complexRestriction_exponent, exponent_zero_iff]
  simp only [← real_character hL h₁ ht h hα hβ φ hφ hc, RealWeil.abelianCoordinate_ofComplex,
    RealCharacterData.complexRestriction_character]
  rfl

end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
