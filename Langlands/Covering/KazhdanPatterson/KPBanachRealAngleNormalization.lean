import Langlands.LocalFactor.Archimedean.Definitions
import Langlands.Representation.NormalizedIntertwining.Archimedean.SmoothRealAngleContinuation
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Banach-valued real angle normalization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Set
open LocalFactor.Archimedean TruncatedMellin
open NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem angleNumerator_zero_at_zero (F : ℝ → E) :
    angleNumerator 0 F 0 = F 0 + F Real.pi := by
  have hend (G : ℝ → E) :
      numerator (endpointAmplitude G) (taylorCoefficients 1 (endpointAmplitude G)) 0 = G 0 := by
    have hG : endpointAmplitude G 0 = G 0 := by
      change ((Real.sqrt (1 - (0 / 2) ^ 2))⁻¹ : ℝ) • G (Real.arcsin (0 / 2)) = G 0
      simp
    simp [numerator, denominator, taylorCoefficients, hG]
  change denominator 1 0 • middleIntegral F 0 + (1 / 2 : ℂ) ^ (0 : ℂ) •
    (numerator (endpointAmplitude F) (taylorCoefficients 1 (endpointAmplitude F)) 0 +
      numerator (endpointAmplitude (fun θ => F (Real.pi - θ)))
        (taylorCoefficients 1 (endpointAmplitude (fun θ => F (Real.pi - θ)))) 0) = _
  simp [hend, denominator]

/-- The reciprocal gamma factor removes the simple pole for even parity. In odd parity the
angle numerator has zero constant term, and the divided slope is taken in the Banach space. -/
def kpBanachRealAngleNormalization (n : ℕ) (p : Fin 2) (F : ℝ → E) (u : ℂ) : E :=
  let D (z : ℂ) := gammaReal.denominator ((n : ℂ) * z + (p.val : ℂ))
  if p = 0 then dslope D 0 u • angleNumerator 0 F u
  else D u • dslope (angleNumerator 0 F) 0 u

/-- The normalized angle integral of a continuously differentiable Banach-valued amplitude is
holomorphic on `Re u > -1` when the endpoint amplitudes sum to zero in odd parity. -/
def KPBanachRealAngleNormalizationStatement [CompleteSpace E] : Prop :=
  ∀ (n : ℕ) (p : Fin 2) (F : ℝ → E), ContDiff ℝ 1 F →
    (p ≠ 0 → F 0 + F Real.pi = 0) →
    DifferentiableOn ℂ (kpBanachRealAngleNormalization n p F) {u | -1 < u.re} ∧
      ∀ u : ℂ, 0 < u.re →
        kpBanachRealAngleNormalization n p F u =
          gammaReal.denominator ((n : ℂ) * u + (p.val : ℂ)) •
            ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ

theorem kpBanachRealAngleNormalization_spec [CompleteSpace E] :
    KPBanachRealAngleNormalizationStatement (E := E) := by
  intro n p F hF hp
  let A := angleNumerator 0 F
  let D (u : ℂ) := gammaReal.denominator ((n : ℂ) * u + (p.val : ℂ))
  let S : Set ℂ := {u | -1 < u.re}
  have hS : S ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [S])
  have hA : DifferentiableOn ℂ A S := by
    simpa [A, S] using differentiableOn_angleNumerator 0 (by simpa using hF)
  have hD : Differentiable ℂ D :=
    gammaReal.entire.comp ((differentiable_id.const_mul (n : ℂ)).add_const (p.val : ℂ))
  have hval (u : ℂ) (hu : 0 < u.re) :
      A u = u • ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ := by
    simpa [A, denominator, Fin.prod_univ_one] using angleNumerator_eq_smul_integral 0
      (by simpa using hF) hu
  by_cases h : p = 0
  · have hzero : gammaReal.denominator 0 = 0 :=
      (gammaReal_isPole 0).mpr ⟨0, by simp⟩
    have hD0 : D 0 = 0 := by simpa [D, h] using hzero
    have hdiff : Differentiable ℂ (dslope D 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hD.differentiableOn
    have he : kpBanachRealAngleNormalization n p F = dslope D 0 • A := by
      funext u
      simp only [kpBanachRealAngleNormalization, ite_eq_left h]
      rfl
    rw [he]
    refine ⟨hdiff.differentiableOn.smul hA, fun u hu => ?_⟩
    · change dslope D 0 u • A u = D u • _
      rw [hval u hu, smul_comm, ← mul_smul]
      rw [show u * dslope D 0 u = D u by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero hD0 u]
  · have hA0 : A 0 = 0 := (angleNumerator_zero_at_zero F).trans (hp h)
    have hdiff := (Complex.differentiableOn_dslope hS).mpr hA
    have he : kpBanachRealAngleNormalization n p F = D • dslope A 0 := by
      funext u
      simp only [kpBanachRealAngleNormalization, ite_eq_right h]
      rfl
    rw [he]
    refine ⟨hD.differentiableOn.smul hdiff, fun u hu => ?_⟩
    · change D u • dslope A 0 u = D u • _
      have hune : u ≠ 0 := fun hu0 => by simp [hu0] at hu
      have hcancel : u • dslope A 0 u = u • ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ := by
        rw [← hval u hu]
        simpa using sub_smul_dslope_of_zero hA0 u
      rw [smul_right_injective E hune hcancel]

end Langlands.KazhdanPatterson
