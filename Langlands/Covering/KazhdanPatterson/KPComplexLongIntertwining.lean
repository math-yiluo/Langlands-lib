import Langlands.Covering.KazhdanPatterson.KPComplexExceptionalIntegrable
import Langlands.Covering.KazhdanPatterson.KPComplexLongIntertwiningCovariance
import Langlands.Covering.KazhdanPatterson.KPComplexPhaseIntegral
import Langlands.Covering.KazhdanPatterson.KPComplexExceptionalWhittakerStatement

/-!
# The exceptional long intertwining integral over `ℂ` lands in the reversed principal series
-/

noncomputable section

open MeasureTheory
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean
open HarmonicAnalysis (AdditiveHaarMeasure)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)

/-- The constant phase `1` on the upper unipotent group. -/
def trivialPhase (r : ℕ) : UnipotentPhase r :=
  ⟨fun _ => 1, continuous_const, fun _ => norm_one⟩

variable {m : ℕ}

/-- For the entry-product Haar measure the long intertwining integral is the open-cell integral
with the trivial phase. -/
theorem longIntertwining_entryHaar_eq_phaseIntegral (ν : AdditiveHaarMeasure ℂ)
    (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    kpComplexLongIntertwiningIntegral (entryHaar ν (m + 1)) f =
      phaseIntegral (trivialPhase m) ν f := by
  have hw : (GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ =
      GeneralLinear.weylLong (m + 1) ℂ := GeneralLinear.weylLong_inv (m + 1) ℂ
  funext g
  simp only [kpComplexLongIntertwiningIntegral, phaseIntegral, trivialPhase, mul_one, hw]

variable {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i))

include hχ in
/-- For the entry-product Haar measure, the long intertwining integral of a vector of the
exceptional principal series lies in the principal series of the reversed characters. -/
theorem longIntertwining_mem_entryHaar {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))
    (ν : AdditiveHaarMeasure ℂ) {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    kpComplexLongIntertwiningIntegral (entryHaar ν (m + 1)) f ∈
      principalSeries ℂ (m + 1) (fun i z => ((χ (m - i) z : ℂˣ) : ℂ)) := by
  let : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
  refine ⟨?_, fun a v g => ?_⟩
  · rw [longIntertwining_entryHaar_eq_phaseIntegral]
    have hf' := hf
    rw [principalSeries_eq_exceptionalData (hχ := hχ)] at hf'
    exact contMDiff_phaseIntegral ν _ _ (isStrictlyDominant_exponent (hχ := hχ) hn hexc) hf'
  · exact longIntegral_diag_mul hf.2 ν a v g

/-- Scaling the Haar measure scales the long intertwining integral. -/
theorem longIntertwining_smul_measure
    [MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ)]
    (μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ)) (c : ℝ≥0)
    (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) :
    kpComplexLongIntertwiningIntegral (c • μ) f =
      ((c : ℝ) : ℂ) • kpComplexLongIntertwiningIntegral μ f := by
  funext g
  simp only [kpComplexLongIntertwiningIntegral, integral_smul_nnreal_measure, Pi.smul_apply,
    NNReal.smul_def, Complex.real_smul, smul_eq_mul]

include hχ in
/-- The long intertwining integral maps the exceptional principal series into the
principal series of the reversed characters, for every Haar measure (the second assertion of
`KPComplexExceptionalWhittakerStatement`). -/
theorem longIntertwining_mem {n : ℕ} (hn : 0 < n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        kpComplexLongIntertwiningIntegral μ f ∈
          principalSeries ℂ (m + 1) (fun i z => ((χ (m - i) z : ℂˣ) : ℂ)) := by
  let : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
  intro μ hμ f hf
  obtain ⟨c, -, rfl⟩ := exists_eq_smul_entryHaar (m := m) lebesgueHaar μ hμ
  rw [longIntertwining_smul_measure]
  exact Submodule.smul_mem _ _ (longIntertwining_mem_entryHaar hχ hn hexc lebesgueHaar hf)

end Langlands.KazhdanPatterson.ComplexExceptional
