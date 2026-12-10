import Langlands.Representation.NormalizedIntertwining.DiscretePairCompactNumerator
import Langlands.Representation.NormalizedIntertwining.DiscretePairCentralDenominator

/-! # Evaluation of the two-block compact denominator -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Unnormalized

open Classification GeneralLinear PadicField.TopologicalData
open Plancherel Plancherel.UnramifiedOperatorFamily RankinSelberg
open _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The central denominator with the lengths, rank and central character values
of the two inducing segments. -/
def segmentPairCentralDenominator (Δ Δ' : Segment.{uV, uF} T) : ℂ[X] :=
  discretePairCentralDenominator T.residueCardinality Δ.rank (min Δ.length Δ'.length)
    (((Δ.length : ℝ) + (Δ'.length : ℝ) - 2) / 2)
    (fun j => (centeredSegmentUniformizerScalar Δ / centeredSegmentUniformizerScalar Δ') ^
      (j.val + 1))

private theorem segmentPairFibreSupportPolynomial_eval_open (Δ Δ' : Segment.{uV, uF} T)
    (s s' : ℂ) :
    (segmentPairFibreSupportPolynomial Δ Δ' s s').eval (segmentOpenUniformizerScalar Δ' s') =
      segmentOpenUniformizerScalar Δ' s' ^ min Δ.length Δ'.length *
        (segmentPairCentralDenominator Δ Δ').eval (spectralPoint T.residueCardinality (s - s')) := by
  let k := min Δ.length Δ'.length
  let a := segmentOpenUniformizerScalar Δ' s'
  rw [segmentPairCentralDenominator, discretePairCentralDenominator_eval T.residueCardinality_gt_one]
  change (segmentPairFibreSupportPolynomial Δ Δ' s s').eval a = a ^ k * _
  simp only [segmentPairFibreSupportPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  have hprod : (∏ _ : Fin k, a) = a ^ k := by simp
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_sub, mul_one]
  have hshift : ((Δ.length : ℝ) + (Δ'.length : ℝ)) / 2 - ((j.val + 1 : ℕ) : ℝ) =
      ((Δ.length : ℝ) + (Δ'.length : ℝ) - 2) / 2 - (j.val : ℝ) := by
    push_cast
    ring
  simp only [a, segmentPairCutUniformizerRatio, hshift, Nat.mul_comm (j.val + 1) Δ.rank]

variable (F) {m : ℕ} (B : BlockShape (m + 1))

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData

set_option Elab.async false in
/-- The specialized compact denominator is the central denominator in the
relative spectral variable times a nonvanishing open-cell scalar power. -/
def DiscretePairCompactDenominatorEvaluationStatement : Prop :=
  ∀ (hB : B.length = 2) (Δ : Fin B.length → Segment.{uV, uF} F.canonicalTopologicalData)
    (s : Fin B.length → ℂ),
    let i₀ := Fin.cast hB.symm (0 : Fin 2)
    let i₁ := Fin.cast hB.symm (1 : Fin 2)
    let k := min (Δ i₀).length (Δ i₁).length
    UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint F.canonicalTopologicalData s))
      (discretePairCompactDenominator F B hB Δ) =
        segmentOpenUniformizerScalar (Δ i₁) (s i₁) ^ k *
          (segmentPairCentralDenominator (Δ i₀) (Δ i₁)).eval
            (spectralPoint F.canonicalTopologicalData.residueCardinality (s i₀ - s i₁))

set_option Elab.async false in
theorem discretePairCompactDenominatorEvaluation :
    DiscretePairCompactDenominatorEvaluationStatement.{uF, uV} F B := by
  intro hB Δ s i₀ i₁ k
  let φ := UnramifiedOperatorFamily.regularEval
    (parameterMap F B (parameterPoint F.canonicalTopologicalData s))
  let poly := segmentPairUniversalSupportPolynomial F B i₀ i₁ (Δ i₀) (Δ i₁)
  let a := segmentOpenUniformizerRegular F B i₁ (Δ i₁)
  change φ.toRingHom (poly.eval a) = _
  rw [← eval_map_apply (p := poly) φ.toRingHom a]
  change (poly.map φ.toRingHom).eval (φ a) = _
  rw [show poly.map φ.toRingHom = segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁) from
      discretePairUniversalSupportPolynomial F B i₀ i₁ (Δ i₀) (Δ i₁) s,
    show φ a = segmentOpenUniformizerScalar (Δ i₁) (s i₁) from
      regularEval_segmentOpenUniformizerRegular F B i₁ (Δ i₁) s]
  exact segmentPairFibreSupportPolynomial_eval_open (Δ i₀) (Δ i₁) (s i₀) (s i₁)

end Langlands.NormalizedIntertwining.Unnormalized
