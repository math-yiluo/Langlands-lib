import Langlands.Stabilization.Local.ChamberTranslation
import Langlands.Stabilization.Local.ChamberInversionProof

/-! # Translation on the imaginary contour and finite Fourier expansion

An imaginary translation multiplies the lattice monomials by phases and moves
the contour along the compact torus. Invariance of the Haar integral then
multiplies each summand of the chamber sum by a phase, and the finiteness part
of the chamber inversion theorem gives a finite expansion uniform in the
imaginary parameter. -/

noncomputable section
open Classical Complex MeasureTheory

namespace Langlands.Stabilization.Local

universe u
namespace Spectral

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- An imaginary translation multiplies a lattice monomial by its phase. -/
theorem monomial_translate (μ : RealTorus Λ) (z : Torus Λ) (x : Λ) :
    monomial x (translate μ z) = monomial x z * phase x μ := by
  change exp (z.property.choose x + I * (μ.out x : ℝ)) = _
  rw [mul_comm I, exp_add]
  exact congrArg (· * phase x μ) (congrFun z.property.choose_spec x)

/-- An imaginary translation of a point of the contour at `ν` is the point of
the same contour at the translated imaginary parameter. -/
theorem translate_contour (μ : RealTorus Λ) (ν : V →ₗ[ℝ] ℝ) (t : RealTorus Λ) :
    translate μ (contour ν t) = contour ν (μ + t) := by
  apply Subtype.ext
  funext x
  change monomial x _ = monomial x _
  rw [monomial_translate, contour_monomial, contour_monomial, phase_add]
  ring

/-- The coefficient of a twisted function is the phase times the coefficient
at the translated point. -/
theorem coefficient_twist (μ : RealTorus Λ) (φ : AffineTorus Λ → ℂ)
    (x : Λ) (z : Torus Λ) :
    coefficient (twist μ φ) x z = phase x μ * coefficient φ x (translate μ z) := by
  simp only [coefficient, stripped, twist, monomial_translate, Units.val_one, one_mul]
  have h : phase x μ ≠ 0 := exp_ne_zero _
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ h]

end Spectral

namespace Chamber
open GMFamily Spectral

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
  (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ)
  (ν : parabolics R a → (a →ₗ[ℝ] ℝ)) (φ : AffineTorus Λ → ℂ)

/-- Twisting multiplies every summand by the phase at its height. -/
theorem summand_twist [σ.IsAddHaarMeasure] (μ : RealTorus Λ) (x : Λ) (P : parabolics R a) :
    summand σ ω ν (twist μ φ) x P = phase x μ * summand σ ω ν φ x P := by
  have h := integral_add_left_eq_self (μ := σ) (fun t => coefficient φ x (contour (ν P) t)) μ
  simp only [summand, coefficient_twist, translate_contour, integral_const_mul, h]
  ring

/-- A scalar eigenvalue of a twist on the function is an eigenvalue on the
chamber sum. -/
theorem chamberSum_eigen (μ : RealTorus Λ) (c : ℂ) (h : ∀ p, twist μ φ p = c * φ p) :
    chamberSum σ ω ν (twist μ φ) = c * chamberSum σ ω ν φ := by
  unfold chamberSum
  rw [mul_finsum]
  apply congrArg finsum
  funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [summand, coefficient, stripped, h, mul_div_assoc, integral_const_mul]
  ring

/-- Proof of `ChamberTranslationStatement`. -/
theorem chamberTranslation : ChamberTranslationStatement.{u} := by
  intro E _ _ _ R a Λ σ _ _ ω ν φ
  refine ⟨summand_twist σ ω ν φ, chamberSum_eigen σ ω ν φ, ?_⟩
  intro L w y hR hL hΛ hω hw hν hφ
  have hf := ((chamberInversion a hR).2 L hL).2 σ ω w ν ν φ y hΛ hω hw hν hν hφ
  let S := hf.1.toFinset
  refine ⟨S, fun μ => ?_⟩
  have hz : ∀ x ∉ S, ∀ P, summand σ ω ν (twist μ φ) x P = 0 := by
    intro x hx P
    have hp : summand σ ω ν φ x P = 0 :=
      by_contra fun hn => hx (hf.1.mem_toFinset.mpr ⟨P, hn⟩)
    rw [summand_twist, hp, mul_zero]
  refine ⟨hz, ?_⟩
  unfold chamberSum
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro x hx
    by_contra hn
    exact hx (Finset.sum_eq_zero fun P _ => hz x hn P))]
  simp only [summand_twist, Finset.mul_sum]

end Chamber
end Langlands.Stabilization.Local
