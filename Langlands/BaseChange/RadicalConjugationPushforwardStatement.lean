import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.BaseChange.TwistedUpperRadicalHaar

/-! # Statement: Haar measure under the commutator map on a block unipotent radical

For a nonarchimedean local field `E`, a block shape `B` of `n` and an element `x` of the block
Levi `M = B.Levi E` whose relative discriminant `D_{G/M}(x) = det(1 - Ad(x)⁻¹; 𝔤/𝔪)` is nonzero,
this module states that the map `u ↦ x⁻¹ u⁻¹ x u` of the block upper unipotent radical `U`
pushes a Haar measure of `U` to `|D_{G/M}(x)|^{-1/2} δ_P(x)^{1/2}` times itself
(`RadicalConjugationPushforwardStatement`). This is the change of variables in the descent of
orbital integrals to a Levi subgroup (Henniart–Lemaire 2011, II.4.5 (1), case `σ = 1`). The
module proves the case of at most two blocks from `map_twistedRadicalFibre`
(`radicalConjugationPushforward_of_length_le_two`) and does not prove the general case. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear
open scoped NNReal

universe v

/-- The change of variables on the unipotent radical in the descent of orbital integrals. Let
`E` be a nonarchimedean local field, `B` a block shape of `n`, `U = B.unipotentSubgroup E` with
a Haar measure `μ`, and `x ∈ B.Levi E` with
`D_{G/M}(x) = relativeParabolicDiscriminant B E x ≠ 0`. Then the map `u ↦ x⁻¹ u⁻¹ x u` of `U`
(`twistedRadicalFibre 1 B x`) carries `μ` to `|D_{G/M}(x)|_E^{-1/2} δ_P(x)^{1/2} μ`, where `|·|_E`
is the normalized absolute value and `δ_P = leviModulus`. -/
def RadicalConjugationPushforwardStatement : Prop :=
  ∀ (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (n : ℕ) (B : BlockShape n)
    [MeasurableSpace (B.unipotentSubgroup E)] [BorelSpace (B.unipotentSubgroup E)]
    (μ : Measure (B.unipotentSubgroup E)) [μ.IsHaarMeasure] (x : B.Levi E),
    relativeParabolicDiscriminant B E x ≠ 0 →
    μ.map (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x) =
      ((NNReal.sqrt (residueAbsoluteNNReal E (relativeParabolicDiscriminant B E x)))⁻¹ *
        NNReal.sqrt ((LocalFieldData.ofInstances E).leviModulus B x : ℝ≥0)) • μ

/-- The coercion of the commutator map: `twistedRadicalFibre 1 B x u = x⁻¹ u⁻¹ x u`. -/
theorem coe_twistedRadicalFibre_one {E : Type v} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
    (x : B.Levi E) (y : B.unipotentSubgroup E) :
    (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x y : GeneralLinear n E) =
      (B.leviEmbedding E x)⁻¹ * (y : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
        (y : GeneralLinear n E) := by
  rw [coe_twistedRadicalFibre, entrywiseAut_one_apply]

/-- The statement holds for block shapes with at most two blocks: there the radical is
abelian, and the case `σ = 1` of `map_twistedRadicalFibre` and
`inv_absolute_det_twistedUpperRadicalOperator` gives the formula. -/
theorem radicalConjugationPushforward_of_length_le_two (E : Type v) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
    (hB : B.length ≤ 2)
    [MeasurableSpace (B.unipotentSubgroup E)] [BorelSpace (B.unipotentSubgroup E)]
    (μ : Measure (B.unipotentSubgroup E)) [μ.IsHaarMeasure] (x : B.Levi E)
    (hx : relativeParabolicDiscriminant B E x ≠ 0) :
    μ.map (twistedRadicalFibre (1 : E ≃ₐ[E] E) B x) =
      ((NNReal.sqrt (residueAbsoluteNNReal E (relativeParabolicDiscriminant B E x)))⁻¹ *
        NNReal.sqrt ((LocalFieldData.ofInstances E).leviModulus B x : ℝ≥0)) • μ := by
  have hD : twistedRelativeParabolicDiscriminant B (1 : E ≃ₐ[E] E) x ≠ 0 := by
    rwa [twistedRelativeParabolicDiscriminant_one]
  rw [map_twistedRadicalFibre (1 : E ≃ₐ[E] E) B μ hB x hD,
    inv_absolute_det_twistedUpperRadicalOperator (1 : E ≃ₐ[E] E) B isCyclicAlgebra_one x hD,
    twistedRelativeParabolicDiscriminant_one]

end Langlands.BaseChange
