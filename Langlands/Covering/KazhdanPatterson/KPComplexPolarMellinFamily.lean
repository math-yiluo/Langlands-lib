import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPBanachComplexPolarNormalization

/-! # Banach-valued continuation for the complex polar integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Metric Set LocalFactor.Archimedean
open private norm_polarPhase polar_mem_closedBall continuous_polarIntegrand
  continuousOn_banachComplexAngularAverage
  from Langlands.Covering.KazhdanPatterson.KPBanachComplexPolarNormalization

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem locallyIntegrable_angularAverage {F : ℂ → E}
    (hF : ContinuousOn F (closedBall 0 1)) (d : ℤ) :
    LocallyIntegrableOn ((Ioc 0 1).indicator (banachComplexAngularAverage d F)) (Ioi 0) := by
  have h := continuousOn_banachComplexAngularAverage hF d
  exact ((h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    |>.integrable_indicator measurableSet_Ioc).locallyIntegrable.locallyIntegrableOn _

private theorem norm_angularAverage_le {F : ℂ → E} {t M : ℝ} {N : ℕ} (d : ℤ) (ht : t ∈ Icc 0 1)
    (h : ∀ y ∈ closedBall (0 : ℂ) 1, ‖F y‖ ≤ M * ‖y‖ ^ N) :
    ‖banachComplexAngularAverage d F t‖ ≤ M * |2 * Real.pi - 0| * t ^ N := by
  calc
    _ ≤ (M * t ^ N) * |2 * Real.pi - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ _
      simpa only [norm_smul, norm_polarPhase, one_mul, mul_one,
        Real.norm_eq_abs, abs_of_nonneg ht.1] using h _ (polar_mem_closedBall ht θ)
    _ = _ := by ring

/-- The reciprocal Gamma factor continues the Banach-valued polar Mellin
integral when the amplitude has a quadratic remainder at the origin. -/
def KPComplexPolarMellinFamilyStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
  ∀ (n : ℕ) (d : ℤ) (F : ℂ → E), ContinuousOn F (closedBall 0 1) →
  ∀ (L : ℂ →L[ℝ] E) (C : ℝ),
    (∀ y ∈ closedBall (0 : ℂ) 1, ‖F y - F 0 - L y‖ ≤ C * ‖y‖ ^ 2) →
    ∃ R : ℂ → E, DifferentiableOn ℂ R {u | -1 < u.re} ∧
      ∀ u : ℂ, 0 < u.re →
        R u = gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2)) •
          mellin ((Ioc 0 1).indicator (banachComplexAngularAverage d F)) (2 * u)

set_option maxHeartbeats 1300000 in
theorem kpComplexPolarMellinFamily : KPComplexPolarMellinFamilyStatement.{u} := by
  intro E _ _ _ n d F hF L C hC
  let P (z : ℂ) := F 0 + L z
  let Q (z : ℂ) := F z - P z
  let A (G : ℂ → E) := (Ioc 0 1).indicator (banachComplexAngularAverage d G)
  let D (u : ℂ) := gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2))
  have hD : Differentiable ℂ D := gammaComplex.entire.comp
    ((differentiable_id.add_const ((d.natAbs : ℂ) / 2)).const_mul (n : ℂ))
  have hP : ContDiff ℝ 2 P := contDiff_const.add L.contDiff
  have hQ : ContinuousOn Q (closedBall 0 1) := hF.sub hP.continuous.continuousOn
  obtain ⟨R, hR, hRval⟩ := kpBanachComplexPolarNormalization_spec n d P
    hP.continuous.continuousOn hP.contDiffOn
  have hloc : ∀ G : ℂ → E, ContinuousOn G (closedBall 0 1) →
      LocallyIntegrableOn (A G) (Ioi 0) := fun G hG => locallyIntegrable_angularAverage hG d
  have hrem (N : ℕ) (G : ℂ → E) :
      TruncatedMellin.remainder (banachComplexAngularAverage d G) (0 : Fin N → E) = A G := by
    simp [TruncatedMellin.remainder, A]
  have hQloc : LocallyIntegrableOn
      (TruncatedMellin.remainder (banachComplexAngularAverage d Q) (0 : Fin 2 → E)) (Ioi 0) :=
    (hrem 2 Q).symm ▸ hloc Q hQ
  have hQbound (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ‖TruncatedMellin.remainder (banachComplexAngularAverage d Q) (0 : Fin 2 → E) t‖ ≤
        (C * |2 * Real.pi - 0|) * t ^ 2 := by
    rw [hrem, show A Q t = banachComplexAngularAverage d Q t from indicator_of_mem ht _]
    exact norm_angularAverage_le d (Ioc_subset_Icc_self ht) (fun z hz => by
      simpa only [Q, P, sub_add_eq_sub_sub] using hC z hz)
  have hM := TruncatedMellin.differentiableOn_mellin_remainder hQloc hQbound
  rw [hrem] at hM
  have hhalf : MapsTo (fun u : ℂ => 2 * u) {u | -1 < u.re} {s | -((2 : ℕ) : ℝ) < s.re} := by
    intro u hu
    change (-1 : ℝ) < u.re at hu
    change -((2 : ℕ) : ℝ) < ((2 : ℂ) * u).re
    norm_num [Complex.mul_re]
    linarith
  refine ⟨fun u => R u + D u • mellin (A Q) (2 * u),
    hR.add (hD.differentiableOn.smul
      (hM.comp (differentiable_id.const_mul 2).differentiableOn hhalf)), ?_⟩
  intro u hu
  have hs : 0 < (2 * u).re := by simpa [Complex.mul_re] using hu
  have hQconv := TruncatedMellin.remainder_mellinConvergent hQloc hQbound
    ((show -((2 : ℕ) : ℝ) < 0 by norm_num).trans hs)
  rw [hrem] at hQconv
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hP.continuous.continuousOn
  have hPloc : LocallyIntegrableOn
      (TruncatedMellin.remainder (banachComplexAngularAverage d P) (0 : Fin 0 → E)) (Ioi 0) :=
    (hrem 0 P).symm ▸ hloc P hP.continuous.continuousOn
  have hPbound (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ‖TruncatedMellin.remainder (banachComplexAngularAverage d P) (0 : Fin 0 → E) t‖ ≤
        (M * |2 * Real.pi - 0|) * t ^ 0 := by
    rw [hrem, show A P t = banachComplexAngularAverage d P t from indicator_of_mem ht _]
    apply norm_angularAverage_le d (Ioc_subset_Icc_self ht)
    simpa using hM
  have hPconv := TruncatedMellin.remainder_mellinConvergent hPloc hPbound
    (s := 2 * u) (by simpa only [Nat.cast_zero, neg_zero] using hs)
  rw [hrem] at hPconv
  have hA : (fun t => A P t + A Q t) = A F := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [A, indicator_of_mem ht, banachComplexAngularAverage]
      have ht' := Ioc_subset_Icc_self ht
      rw [← intervalIntegral.integral_add
        ((continuous_polarIntegrand hP.continuous.continuousOn d ht').intervalIntegrable _ _)
        ((continuous_polarIntegrand hQ d ht').intervalIntegrable _ _)]
      simp only [← smul_add, Q, add_sub_cancel]
    · simp [A, ht]
  change R u + D u • mellin (A Q) (2 * u) = D u • mellin (A F) (2 * u)
  have hval : R u = D u • mellin (A P) (2 * u) := hRval u hu
  rw [hval, ← smul_add, ← (hasMellin_add hPconv hQconv).2, hA]

end Langlands.KazhdanPatterson
