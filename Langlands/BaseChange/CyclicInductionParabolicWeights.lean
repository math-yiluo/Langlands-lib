import Langlands.BaseChange.OrdinarySphericalTwoBlockOrbitalDescent
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular
import Langlands.BaseChange.TwistedUpperRadicalHaar
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.RankinSelberg.TwoBlockDeformationNonvanishing

/-! # The discriminant normalization of the two-block descent scalar -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.Unramified
open Langlands.GodementJacquet.TwoBlock Langlands.RankinSelberg Langlands.RankinSelberg.TwoBlockJacquet
open Langlands.HarmonicAnalysis TwistedLocalDescent
open scoped NNReal

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {r : ℕ} {m : Fin 2 → ℕ} (h : ∑ i, (m i + 1) = r + 1)

local notation "B" => succBlockShape m h
local notation "I" => Fin (m 0 + 1) × Fin (m 1 + 1)

private def rectangularLowerPosition (x : I) : LowerPosition B :=
  ⟨((B).index 1 x.2, (B).index 0 x.1), by
    rw [coordinateBlock_index, coordinateBlock_index]
    show (0 : Fin 2) < 1
    decide⟩

private def rectangularLowerPositionEquiv : I ≃ LowerPosition B := by
  refine Equiv.ofBijective (rectangularLowerPosition h) ⟨?_, ?_⟩
  · intro x y heq
    have hPair := congrArg Subtype.val heq
    exact Prod.ext (((B).index 0).injective (congrArg Prod.snd hPair))
      (((B).index 1).injective (congrArg Prod.fst hPair))
  · intro z
    rcases hx : (B).indexEquiv.symm z.val.2 with ⟨i, a⟩
    rcases hy : (B).indexEquiv.symm z.val.1 with ⟨j, b⟩
    have hlt : i < j := by simpa only [BlockShape.coordinateBlock, hx, hy] using z.property
    have hNat : i.val < j.val := hlt
    have hiLt : i.val < 2 := i.isLt
    have hjLt : j.val < 2 := j.isLt
    have hi : i = 0 := by
      apply Fin.ext
      change i.val = 0
      omega
    have hj : j = 1 := by
      apply Fin.ext
      change j.val = 1
      omega
    subst i
    subst j
    have ha : (B).index 0 a = z.val.2 := by
      have he := congrArg (B).indexEquiv hx
      exact he.symm.trans ((B).indexEquiv.apply_symm_apply _)
    have hb : (B).index 1 b = z.val.1 := by
      have he := congrArg (B).indexEquiv hy
      exact he.symm.trans ((B).indexEquiv.apply_symm_apply _)
    exact ⟨(a, b), Subtype.ext (Prod.ext hb ha)⟩

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "Rect" => Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) K
local notation "L" => lowerLie (E := K) B

local instance inductionWeightFieldMeasurable : MeasurableSpace K := borel _
local instance inductionWeightFieldBorel : BorelSpace K := ⟨rfl⟩
local instance inductionWeightFieldSecondCountable : SecondCountableTopology K := (T).secondCountableTopology

private def lowerRectCoordinates : L ≃ₗ[K] (I → K) :=
  (lowerLieEquiv B).trans
    (LinearEquiv.piCongrLeft' K (fun _ : LowerPosition B => K) (rectangularLowerPositionEquiv h).symm)

set_option maxHeartbeats 1300000 in
/-- The two-block radical Jacobian agrees with the determinant of the upper
operator specialized to the identity twist. -/
theorem det_twistedUpperRadicalOperator_one_eq_ordinaryRadicalMatrix (x : (B).Levi K) :
    (twistedUpperRadicalOperator B (1 : K ≃ₐ[K] K) x).det = (ordinaryRadicalMatrix h x).det := by
  let hB : (B).length ≤ 2 := le_rfl
  let v (X : Rect) : (B).unipotentSubgroup K :=
    ⟨upperRadical h K X, RankinSelberg.TwoBlockDeformation.upperRadical_mem_unipotentSubgroup h K X⟩
  let U := twoBlockRadicalCoordinates (E := K) B hB
  let e := lowerRectCoordinates h F
  let D (X : Rect) : Rect := X - ((x 0)⁻¹ : GeneralLinear (m 0 + 1) K).val * X * (x 1).val
  have hCoord (X : Rect) : e (U (v X)).toAdd = rectangularCoordinates X := by
    funext ⟨i, j⟩
    change ((upperRadical h K X).val - 1).transpose ((B).index 1 j) ((B).index 0 i) = X i j
    have hij : (B).index 0 i ≠ (B).index 1 j := by
      intro heq
      have hc := congrArg (B).coordinateBlock heq
      rw [coordinateBlock_index, coordinateBlock_index] at hc
      exact (by decide : (0 : Fin 2) ≠ 1) hc
    rw [Matrix.transpose_apply, Matrix.sub_apply, upperRadical_index_zero_one,
      Matrix.one_apply_ne hij, sub_zero]
  have hFibre (X : Rect) : twistedRadicalFibre (1 : K ≃ₐ[K] K) B x (v X) = v (D X) := by
    apply Subtype.ext
    rw [coe_twistedRadicalFibre, entrywiseAut_one_apply]
    change ((B).leviEmbedding K x)⁻¹ * (upperRadical h K X)⁻¹ * (B).leviEmbedding K x *
      upperRadical h K X = upperRadical h K (D X)
    rw [show ((B).leviEmbedding K x)⁻¹ * (upperRadical h K X)⁻¹ * (B).leviEmbedding K x *
        upperRadical h K X = ((B).leviEmbedding K x)⁻¹ *
          ((upperRadical h K X)⁻¹ * (B).leviEmbedding K x * upperRadical h K X) by group,
      upperRadical_conj_leviEmbedding h x X]
    change ((B).leviEmbedding K x)⁻¹ * ((B).leviEmbedding K x * upperRadical h K (D X)) = _
    exact inv_mul_cancel_left _ _
  have hOp : e.conj (twistedUpperRadicalOperator B (1 : K ≃ₐ[K] K) x) =
      Matrix.toLin' (ordinaryRadicalMatrix h x) := by
    apply LinearMap.ext
    intro v₀
    obtain ⟨X, rfl⟩ := rectangularCoordinates.surjective v₀
    change e (twistedUpperRadicalOperator B (1 : K ≃ₐ[K] K) x (e.symm (rectangularCoordinates X))) = _
    rw [← hCoord X, e.symm_apply_apply, ← twoBlockRadicalCoordinates_twistedRadicalFibre B
      (1 : K ≃ₐ[K] K) hB x (v X), hFibre, hCoord (D X), hCoord X, ordinaryRadicalMatrix_apply]
  calc (twistedUpperRadicalOperator B (1 : K ≃ₐ[K] K) x).det
      = (e.conj (twistedUpperRadicalOperator B (1 : K ≃ₐ[K] K) x)).det :=
        (LinearMap.det_conj (twistedUpperRadicalOperator B (1 : K ≃ₐ[K] K) x) e).symm
    _ = (Matrix.toLin' (ordinaryRadicalMatrix h x)).det := congrArg LinearMap.det hOp
    _ = (ordinaryRadicalMatrix h x).det := LinearMap.det_toLin' _

private theorem coe_residueAbsoluteNNReal (a : K) :
    ((residueAbsoluteNNReal K a : ℝ≥0) : ℝ) = LocalField.residueNormalizedAbsoluteValue K a := rfl

private theorem leviModulus_ofInstances_eq (x : (B).Levi K) :
    (LocalFieldData.ofInstances K).leviModulus B x = (T).leviModulus B x := by
  apply Units.ext
  apply NNReal.eq
  rw [LocalFieldData.leviModulus_apply, (T).leviModulus_apply]
  simp only [Units.coe_prod, NNReal.coe_prod, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    NNReal.coe_div, NNReal.coe_pow, LocalFieldData.determinantNorm_coe, (T).determinantNorm_coe,
    TwistedLocalDescent.normalizedAbs_ofInstances, (T).residueNormalizedAbsoluteValue_eq_normalizedAbs]

set_option maxHeartbeats 1200000 in
/-- With the centralizer scalar separated, the ordinary and determinant-weighted
spherical descent factor is the inverse square root of the relative discriminant. -/
theorem ordinaryTwoBlockOrbitalFactor_eq_discriminant (x : (B).Levi K)
    (hx : IsRegularSemisimple ((B).leviEmbedding K x)) (c : ℝ≥0) :
    ordinaryTwoBlockOrbitalFactor F h x c = ((c : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue K
        (relativeParabolicDiscriminant B K x)) : ℝ) : ℂ)⁻¹ := by
  have hD : twistedRelativeParabolicDiscriminant B (1 : K ≃ₐ[K] K) x ≠ 0 := by
    rw [twistedRelativeParabolicDiscriminant_one]
    exact relativeParabolicDiscriminant_ne_zero B hx
  have hScale := inv_absolute_det_twistedUpperRadicalOperator (1 : K ≃ₐ[K] K) B
    isCyclicAlgebra_one x hD
  have hAbs (a : K) : residueAbsoluteNNReal K a = (T).normalizedAbsHom a :=
    NNReal.eq ((T).residueNormalizedAbsoluteValue_eq_normalizedAbs a)
  rw [twistedRelativeParabolicDiscriminant_one,
    det_twistedUpperRadicalOperator_one_eq_ordinaryRadicalMatrix h F x,
    hAbs (ordinaryRadicalMatrix h x).det, leviModulus_ofInstances_eq h F x] at hScale
  have hScaleComplex := congrArg (fun a : ℝ≥0 => ((a : ℝ) : ℂ)) hScale
  have hScale' : ((((T).normalizedAbsHom (ordinaryRadicalMatrix h x).det)⁻¹ : ℝ≥0).toReal : ℂ) =
      ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue K (relativeParabolicDiscriminant B K x)) : ℝ) : ℂ)⁻¹ *
        ((T).leviHalfModulus B x : ℂ) := by
    simpa only [NNReal.coe_mul, Complex.ofReal_mul, NNReal.coe_inv, Complex.ofReal_inv,
      Real.coe_sqrt, PadicField.TopologicalData.leviHalfModulus_apply,
      coe_residueAbsoluteNNReal F] using hScaleComplex
  unfold ordinaryTwoBlockOrbitalFactor
  rw [hScale', mul_assoc, mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]

/-- The normalization of the two-block descent scalar by the relative discriminant. -/
def CyclicInductionParabolicWeightsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ) (m : Fin 2 → ℕ)
    (h : ∑ i, (m i + 1) = r + 1) (x : (succBlockShape m h).Levi F.Carrier),
    IsRegularSemisimple ((succBlockShape m h).leviEmbedding F.Carrier x) →
    ∀ c : ℝ≥0, ordinaryTwoBlockOrbitalFactor F h x c = ((c : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue F.Carrier
        (relativeParabolicDiscriminant (succBlockShape m h) F.Carrier x)) : ℝ) : ℂ)⁻¹

theorem cyclicInductionParabolicWeights : CyclicInductionParabolicWeightsStatement.{u} := by
  intro p _ F r m h x hx c
  exact ordinaryTwoBlockOrbitalFactor_eq_discriminant h F x hx c

end Langlands.BaseChange
