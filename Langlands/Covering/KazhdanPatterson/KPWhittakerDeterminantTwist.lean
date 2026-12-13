import Langlands.Covering.GenuineBorelDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement

/-! # Determinant twists of Eisenstein Whittaker coefficients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Matrix _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicBlockDeterminantCharacter

variable {K : Type*} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s) (ψ : AddChar (Adeles K) Circle)

set_option maxHeartbeats 800000 in
private theorem blockWhittakerAverage_borelDeterminantTwist
    {a b : ℕ} (h : a + b = r) (z : ℂ) (φ : E → ℂ) :
    blockWhittakerAverage (U.lift h) ψ (fun g => borelDeterminantTwist (p g) z * φ g) =
      fun g => borelDeterminantTwist (p g) z * blockWhittakerAverage (U.lift h) ψ φ g := by
  have hdet (X : Matrix (Fin a) (Fin b) (Adeles K)) :
      determinantNorm K r (p (U.lift h (Multiplicative.ofAdd X))) = 1 := by
    rw [U.isUnipotentLift h X]
    change IdeleAbsoluteValue.full K (determinant (blockUnipotent h X)) = 1
    rw [determinant_blockUnipotent, map_one]
  funext g
  unfold blockWhittakerAverage constantTermIntegrand
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hnorm :
      determinantNorm K r (p (U.lift h (Multiplicative.ofAdd (matrixLift X)) * g)) =
        determinantNorm K r (p g) := by
    simp only [map_mul, hdet, one_mul]
  simp only [borelDeterminantTwist, hnorm]
  exact mul_left_comm _ _ _

/-- In the Whittaker coefficient of an Eisenstein series induced from a flat family, a
common parameter shift acts by the determinant twist at the evaluation point. -/
theorem borelWhittakerCoefficient_genuineEisensteinSeries_flat_add_const
    (f : E → ℂ) (ν : Fin r → ℂ) (z : ℂ) (g : E) :
    borelWhittakerCoefficient U ψ
        (genuineEisensteinSeries s (BlockShape.singletons r)
          (flatBorelFamily p f (fun i => ν i + z))) g =
      borelDeterminantTwist (p g) z * borelWhittakerCoefficient U ψ
        (genuineEisensteinSeries s (BlockShape.singletons r) (flatBorelFamily p f ν)) g := by
  rw [funext (genuineEisensteinSeries_flat_add_const U.comp_rational
    (BlockShape.singletons r) f ν z)]
  unfold borelWhittakerCoefficient
  generalize genuineEisensteinSeries s (BlockShape.singletons r) (flatBorelFamily p f ν) = φ
  generalize List.finRange r = l
  induction l generalizing φ with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, blockWhittakerAverage_borelDeterminantTwist, ih]

end Langlands.KazhdanPatterson
