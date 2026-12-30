import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularParameter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitSpectrum
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactGrades
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallExpansion

/-! # Polar coordinates of a single affine position -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean ArchimedeanFactors
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open scoped Classical NNReal

namespace SmoothModel.Wall.Position

open RealKernel ComplexKernel

/-- Read the sign from the value on the nonidentity compact element. -/
theorem parity_of_value {χ : RealCharacterData} {e : Fin 2}
    (h : (χ.character (-1) : ℂ) = (-1 : ℂ) ^ e.val) : χ.parity = e := by
  have he : (-1 : ℂ) ^ χ.parity.val = (-1 : ℂ) ^ e.val := by
    rw [← h, χ.character_eq]
    norm_num
  generalize χ.parity = p at *
  fin_cases p <;> fin_cases e <;> norm_num at *

/-- Read the integer weight on the unit circle. -/
theorem weight_of_values {χ : ComplexCharacterData} {k : ℤ}
    (h : ∀ z : ComplexWeil, ‖(z : ℂ)‖ = 1 → (χ.character z : ℂ) = (z : ℂ) ^ k) :
    χ.weight = k := by
  apply CompactGrade.weight_eq
  intro z hz
  simpa [χ.character_eq, hz] using h z hz

theorem sign_expansion (n : ℕ+) (χ : RealCharacterData) (hχ : χ.exponent = 0)
    (a s : ℂ) {e : Fin 2} (he : (χ.character (-1) : ℂ) = (-1 : ℂ) ^ e.val) :
    Expansion a s (signSpectrum n χ hχ) [⟨.inl e, n.val * a, n.val * s⟩] := by
  have h := Expansion.cons (a := a) (s := s) n (Term.direct (c := 1) (hc := one_pos)
    (RealBlocks.singleCharacter χ (by rw [hχ]; rfl))) Expansion.nil
  simpa only [signSpectrum, WallSpectrum.real, RealBlocks.singleCharacter,
    List.map_cons, List.map_nil, List.append_nil,
    direct, sign, parity_of_value he, hχ, add_zero] using h

theorem angular_expansion (n : ℕ+) (χ : ComplexCharacterData) (hχ : χ.exponent = 0)
    (a s : ℂ) {k : ℤ}
    (hk : ∀ z : ComplexWeil, ‖(z : ℂ)‖ = 1 → (χ.character z : ℂ) = (z : ℂ) ^ k) :
    Expansion a s (angularSpectrum n χ hχ) [⟨.inr k.natAbs, n.val * a, n.val * s⟩] := by
  have h := Expansion.cons (a := a) (s := s) n (Term.complex (c := 1) (hc := one_pos)
    (ComplexBlocks.singleCharacter χ (by rw [hχ]; rfl))) Expansion.nil
  simpa only [angularSpectrum, WallSpectrum.complex, ComplexBlocks.singleCharacter,
    List.map_cons, List.map_nil, List.append_nil,
    angular, weight_of_values hk, hχ, add_zero] using h

end SmoothModel.Wall.Position

namespace ArchimedeanClassical.RelativeGrading

/-- Positive real inputs to either Weil group in logarithmic coordinates. -/
def radialUnit (t : ℝ) : ComplexWeil :=
  Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')

theorem radialUnit_value (χ : ComplexCharacterData) (t : ℝ) :
    (χ.character (radialUnit t) : ℂ) = Complex.exp ((t : ℂ) * (2 * χ.exponent)) := by
  have ht : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have hz : ‖(radialUnit t : ℂ)‖ = Real.exp t := by
    change ‖(Real.exp t : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  rw [χ.character_eq, hz, show (radialUnit t : ℂ) = Real.exp t by rfl,
    div_self ht, one_zpow, one_mul, Complex.cpow_def_of_ne_zero ht,
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]

theorem exponent_eq_iff (χ : ComplexCharacterData) (s : ℂ) :
    χ.exponent = s ↔ ∀ t : ℝ, (χ.character (radialUnit t) : ℂ) =
      Complex.exp ((t : ℂ) * (2 * s)) := by
  simp only [radialUnit_value]
  refine ⟨fun h t => by rw [h], fun h => ?_⟩
  have hd := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (2 * χ.exponent)).cexp
  have hs := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (2 * s)).cexp
  rw [funext h] at hd
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  simpa using hd.unique hs

variable {κ : Kind} {n : ℕ} {L : Levi κ n} {P : Path (Weight n)} {α : Lattice n}
  (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L) (ht : Twist.split.Fits L)
  (h : L.splitCenter = ⊤) (hα : α ∈ positive κ n) (hβ : restrict L α ∈ P.P₁)

include h hα hβ in
theorem complex_offset (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
    (hφ : φ.Bounded) {χ : ComplexCharacterData} {hχ : χ.exponent.re = 0}
    (hc : complexModelAt hL h₁ ht φ hφ (restrict L α) = ComplexBlocks.singleCharacter χ hχ)
    (s : ℂ) : χ.exponent = s ↔ ∀ t : ℝ,
      φ.rootValue α (radialUnit t) = Complex.exp ((t : ℂ) * (2 * s)) := by
  rw [exponent_eq_iff]
  simp only [complex_character hL h₁ ht h hα hβ φ hφ hc]

include h hα hβ in
theorem real_offset (φ : ClassicalAdjoint.Parameter L .split component)
    (hφ : φ.Bounded) {χ : RealCharacterData} {hχ : χ.exponent.re = 0}
    (hc : realModelAt hL h₁ ht φ hφ (restrict L α) = RealBlocks.singleCharacter χ hχ)
    (s : ℂ) : χ.exponent = s ↔ ∀ t : ℝ,
      φ.rootValue α (RealWeil.ofComplex (radialUnit t)) = Complex.exp ((t : ℂ) * (2 * s)) := by
  rw [← χ.complexRestriction_exponent, exponent_eq_iff]
  simp only [← real_character hL h₁ ht h hα hβ φ hφ hc, RealWeil.abelianCoordinate_ofComplex,
    RealCharacterData.complexRestriction_character]
  rfl

end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
