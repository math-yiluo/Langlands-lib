import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSmoothing
import Langlands.Global.RankinSelberg.ArchimedeanDeterminantProducts
import Langlands.Representation.Conductor.OrderedUnramifiedProductComparison
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

section Local
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{0} p)
local notation "D" => K.canonicalTopologicalData
local notation "hπ" => uniformizerUnit_isUniformizingElement K
private theorem card_valid : IsResidueCardinality (F := K.Carrier) (D).residueCardinality := rfl

theorem normalizedAbs_ord (a : K.Carrierˣ) :
    (D).normalizedAbs a = ((D).residueCardinality : ℝ) ^ (-ord hπ a) := by
  exact Langlands.Conductor.OrderedUnramifiedProductComparison.data_normalizedAbs hπ (card_valid K) a

private theorem sqrt_zpow_nat (q : ℕ) (n : ℤ) :
    Real.sqrt ((q : ℝ) ^ n) = Real.sqrt (q : ℝ) ^ n := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (map_zpow₀ NNReal.sqrtHom (q : ℝ≥0) n)
  change ((NNReal.sqrt ((q : ℝ≥0) ^ n) : ℝ≥0) : ℝ) = (↑(NNReal.sqrt (q : ℝ≥0) ^ n) : ℝ) at h
  simpa only [Real.coe_sqrt, NNReal.coe_zpow, NNReal.coe_natCast] using h

theorem halfModulusCharacter_ratio (b : Borel (F := K.Carrier) 1) :
    (halfModulusCharacter hπ 1 (card_valid K) b : ℂ) =
      (Real.sqrt ((D).normalizedAbs (diagonalUnit 1 0 b) /
        (D).normalizedAbs (diagonalUnit 1 1 b)) : ℂ) := by
  have hq : 0 < ((D).residueCardinality : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (D).residueCardinality_gt_one
  rw [halfModulusCharacter_apply, normalizedAbs_ord K, normalizedAbs_ord K,
    ← zpow_sub₀ hq.ne', sqrt_zpow_nat, Complex.ofReal_zpow, Fin.sum_univ_two]
  congr 1
  norm_num
  ring
private theorem normalizedAbs_uniformizer : (D).normalizedAbs (D).uniformizerUnit =
    ((D).residueCardinality : ℝ)⁻¹ := by
  rw [normalizedAbs_ord, ord_uniformizer, zpow_neg_one]

theorem borelMultiplier_ratio (χ : Fin 2 → K.Carrierˣ →* ℂˣ) (b : Borel (F := K.Carrier) 1) :
    (borelMultiplier K χ b : ℂ) =
      (Real.sqrt ((D).normalizedAbs (diagonalUnit 1 0 b) /
        (D).normalizedAbs (diagonalUnit 1 1 b)) : ℂ) * ∏ i, (χ i (diagonalUnit 1 i b) : ℂ) := by
  rw [borelMultiplier, Units.val_mul, Units.coe_prod, halfModulusCharacter_ratio]

end Local

variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)

/-- Logarithm of the normalized norm of the canonical uniformizer. -/
def uniformizerLog : ℝ :=
  Real.log ‖((padicField v).canonicalTopologicalData.uniformizerUnit.val : FiniteCompletion F v)‖

theorem uniformizerLog_neg : uniformizerLog v < 0 := by
  let D := (padicField v).canonicalTopologicalData
  have hq : (1 : ℝ) < D.residueCardinality := by exact_mod_cast D.residueCardinality_gt_one
  rw [uniformizerLog, ← RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm F v,
    normalizedAbs_uniformizer, Real.log_inv]
  exact neg_neg_of_pos (Real.log_pos hq)

theorem borelMultiplier_norm (χ : Fin 2 → (padicField v).Carrierˣ →* ℂˣ)
    (b : Borel (F := (padicField v).Carrier) 1) :
    (borelMultiplier (padicField v) χ b : ℂ) =
    (Real.sqrt (‖((diagonalUnit 1 0 b).val : FiniteCompletion F v)‖ /
      ‖((diagonalUnit 1 1 b).val : FiniteCompletion F v)‖) : ℂ) * ∏ i, (χ i (diagonalUnit 1 i b) : ℂ) := by
  rw [borelMultiplier_ratio,
    RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm F v,
    RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm F v]

end Langlands.KazhdanPatterson.RankTwoMoments
