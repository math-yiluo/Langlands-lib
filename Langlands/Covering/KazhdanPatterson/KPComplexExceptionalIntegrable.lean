import Langlands.Covering.KazhdanPatterson.KPComplexExceptionalData
import Langlands.Global.RankinSelberg.ComplexJacquetChamberConvergence

/-!
# Absolute convergence of the exceptional intertwining and Jacquet integrals over `ℂ`
-/

noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean
open HarmonicAnalysis (AdditiveHaarMeasure UnitaryAdditiveCharacter)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)
open Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence
  (integrable_openCell_of_borelCovariance)

/-- Lebesgue measure on `ℂ`, as an additive Haar measure. -/
def lebesgueHaar : AdditiveHaarMeasure ℂ := ⟨volume, inferInstance, inferInstance⟩

variable {m : ℕ} {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i))

theorem continuous_and_covariance_of_mem {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    Continuous f ∧ ∀ (a : Fin (m + 1) → ℂˣ) (u : GeneralLinear.upperUnipotent (m + 1) ℂ)
      (x : Langlands.GeneralLinear (m + 1) ℂ),
      f (GeneralLinear.Iwasawa.diagonalUnits a * u.val * x) =
        principalSeriesCharacter ℂ (m + 1)
          (complexPositionCharacter (exceptionalData m χ hχ)) a * f x := by
  rw [principalSeries_eq_exceptionalData (hχ := hχ), complexStandardModule,
    mem_principalSeries_iff] at hf
  exact ⟨hf.1.continuous, hf.2⟩

include hχ in
/-- The long intertwining integrand is integrable for the entry-product Haar measure. -/
theorem integrable_longIntertwining_entryHaar {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))
    {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)))
    (g : Langlands.GeneralLinear (m + 1) ℂ) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    Integrable (fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
      f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
        (u : Langlands.GeneralLinear (m + 1) ℂ) * g)) (entryHaar lebesgueHaar (m + 1)) := by
  obtain ⟨hcont, hcov⟩ := continuous_and_covariance_of_mem hχ hf
  have h := integrable_openCell_of_borelCovariance lebesgueHaar isPhasePower_exceptionalData
    (isStrictlyDominant_exponent (hχ := hχ) hn hexc) hcont hcov g
  have hw : (GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ =
      GeneralLinear.weylLong (m + 1) ℂ := GeneralLinear.weylLong_inv (m + 1) ℂ
  simpa only [hw] using h

include hχ in
/-- The long intertwining integral converges absolutely for every Haar measure (the first
assertion of `KPComplexExceptionalWhittakerStatement`). -/
theorem integrable_longIntertwining {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        ∀ g : Langlands.GeneralLinear (m + 1) ℂ,
          Integrable (fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
            f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
              (u : Langlands.GeneralLinear (m + 1) ℂ) * g)) μ := by
  intro μ hμ f hf g
  obtain ⟨c, -, rfl⟩ := exists_eq_smul_entryHaar (m := m) lebesgueHaar μ hμ
  exact (integrable_longIntertwining_entryHaar hχ hn hexc hf g).smul_measure_nnreal

theorem continuous_conj_standardCharacter (ψ : UnitaryAdditiveCharacter ℂ) :
    Continuous fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
      conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) :=
  Complex.continuous_conj.comp
    (Units.continuous_val.comp (Whittaker.standardCharacterContinuous ψ m).continuous)

include hχ in
/-- The Jacquet integral converges absolutely for every Haar measure (the convergence assertion
in the last part of `KPComplexExceptionalWhittakerStatement`). -/
theorem integrable_jacquet {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))
    (ψ : UnitaryAdditiveCharacter ℂ) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        Integrable (fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
          conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) *
            f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
              (u : Langlands.GeneralLinear (m + 1) ℂ))) μ := by
  let : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
  have : BorelSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := ⟨rfl⟩
  intro μ hμ f hf
  have h := integrable_longIntertwining hχ hn hexc μ hμ f hf 1
  simp only [mul_one] at h
  refine h.bdd_mul (c := 1) (continuous_conj_standardCharacter ψ).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Complex.norm_conj, Whittaker.norm_standardCharacter]

end Langlands.KazhdanPatterson.ComplexExceptional
