import Langlands.Representation.NormalizedIntertwining.DiscretePairCompactNumerator
import Langlands.Representation.NormalizedIntertwining.DiscretePairCentralDenominator

/-! # Evaluation of the two-block compact denominator -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open Classification GeneralLinear PadicField.TopologicalData Plancherel _root_.Polynomial
  RankinSelberg Unnormalized

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The unitary phase in the scalar ratio of the cut with `i + 1` entries. -/
def segmentPairCutPhase (Δ Δ' : Segment.{uV, uF} T)
    (i : Fin (min Δ.length Δ'.length)) : ℂ :=
  (centeredSegmentUniformizerScalar Δ / centeredSegmentUniformizerScalar Δ') ^ (i.val + 1)

/-- The central cut polynomial in the relative spectral coordinate. -/
def segmentPairCentralPolynomial (Δ Δ' : Segment.{uV, uF} T) : ℂ[X] :=
  discretePairCentralDenominator T.residueCardinality Δ.rank (min Δ.length Δ'.length)
    (((Δ.length : ℝ) - 1) / 2 + ((Δ'.length : ℝ) - 1) / 2) (segmentPairCutPhase Δ Δ')

/-- For unitary phases a zero of the central cut polynomial determines a grade
and a linear factor with nonvanishing cofactor. -/
theorem segmentPairCentralPolynomial_simple (Δ Δ' : Segment.{uV, uF} T)
    (ha : ∀ i, ‖segmentPairCutPhase Δ Δ' i‖ = 1) (z : ℂ) :
    let x := spectralPoint T.residueCardinality z
    (segmentPairCentralPolynomial Δ Δ').eval x = 0 →
      ∃ (i : Fin (min Δ.length Δ'.length)) (Q : ℂ[X]),
        z.re = (i : ℕ) - (((Δ.length : ℝ) - 1) / 2 + ((Δ'.length : ℝ) - 1) / 2) ∧
        Q.eval x ≠ 0 ∧ segmentPairCentralPolynomial Δ Δ' = (1 - C x⁻¹ * X) * Q :=
  discretePairCentralDenominator_simple T.residueCardinality Δ.rank
    (min Δ.length Δ'.length) T.residueCardinality_gt_one Δ.rank_pos
    _ (segmentPairCutPhase Δ Δ') ha z

variable (F)

local notation "T₀" => F.canonicalTopologicalData
local instance compactDenominatorFieldTopology : TopologicalSpace F.Carrier := (T₀).topology
local instance compactDenominatorFieldRing : IsTopologicalRing F.Carrier := isTopologicalRing (T₀)
local instance compactDenominatorFieldValuativeRel : ValuativeRel F.Carrier := (T₀).valuativeRel
local instance compactDenominatorFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T₀).localField

/-- After restriction to determinant twists, the compact denominator is the product
of a nonvanishing open-cell scalar power and the relative central polynomial. -/
theorem discretePairCompactDenominator_eval {m : ℕ} (B : BlockShape (m + 1))
    (hB : B.length = 2) (Δ : Fin B.length → Segment.{uV, uF} T₀) (s : Fin B.length → ℂ) :
    let i := Fin.cast hB.symm (0 : Fin 2)
    let j := Fin.cast hB.symm (1 : Fin 2)
    regularEval T₀ (parameterRegular F B (discretePairCompactDenominator F B hB Δ)) s =
      segmentOpenUniformizerScalar (Δ j) (s j) ^ min (Δ i).length (Δ j).length *
        (segmentPairCentralPolynomial (Δ i) (Δ j)).eval
          (spectralPoint F.canonicalTopologicalData.residueCardinality (s i - s j)) := by
  intro i j
  let e := UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T₀ s))
  let a := segmentOpenUniformizerScalar (Δ j) (s j)
  let z := s i - s j
  change e.toRingHom ((segmentPairUniversalSupportPolynomial F B i j (Δ i) (Δ j)).eval
    (segmentOpenUniformizerRegular F B j (Δ j))) = _
  rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]
  change ((segmentPairUniversalSupportPolynomial F B i j (Δ i) (Δ j)).map
    (UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T₀ s))).toRingHom).eval
    (UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T₀ s))
      (segmentOpenUniformizerRegular F B j (Δ j))) = _
  rw [discretePairUniversalSupportPolynomial F B, regularEval_segmentOpenUniformizerRegular]
  rw [segmentPairCentralPolynomial, discretePairCentralDenominator_eval
    F.canonicalTopologicalData.residueCardinality_gt_one]
  simp only [segmentPairFibreSupportPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  change (∏ k : Fin (min (Δ i).length (Δ j).length),
    (a - a * segmentPairCutUniformizerRatio (Δ i) (Δ j) (k.val + 1) z)) = _
  have hpow : a ^ min (Δ i).length (Δ j).length =
      ∏ _ : Fin (min (Δ i).length (Δ j).length), a := by simp
  rw [show segmentOpenUniformizerScalar (Δ j) (s j) = a from rfl, hpow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [segmentPairCutUniformizerRatio, segmentPairCutPhase]
  have hshift :
      ((Δ i).length + (Δ j).length : ℝ) / 2 - (↑(k.val + 1) : ℝ) =
        ((↑(Δ i).length : ℝ) - 1) / 2 + ((↑(Δ j).length : ℝ) - 1) / 2 - (k.val : ℝ) := by
    push_cast
    ring
  rw [hshift, mul_sub, mul_one, Nat.mul_comm (k.val + 1) (Δ i).rank]

end Langlands.NormalizedIntertwining
