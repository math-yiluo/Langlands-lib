import Langlands.Group.GL.BlockScalarRadicalMeasure
import Langlands.Group.GL.ParabolicQuotient

/-! # Transport of scalar radical measures by conjugation -/

noncomputable section

namespace Langlands.GeneralLinear.BlockShape

open MeasureTheory Set
open scoped ENNReal

universe u

variable {n : ℕ} (B : BlockShape n) (R : Type u) [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- The upper radical identified with its conjugate in the ambient general linear group. -/
def conjugatedRadicalEquiv (g : GeneralLinear n R) (U : Subgroup (GeneralLinear n R))
    (hU : (B.unipotentSubgroup R).map (MulAut.conj g).toMonoidHom = U) :
    B.unipotentRadical R ≃ₜ* U := by
  subst U
  let e := (MulAut.conj g).subgroupMap (B.unipotentSubgroup R)
  let f : B.unipotentSubgroup R ≃ₜ* (B.unipotentSubgroup R).map (MulAut.conj g).toMonoidHom :=
    { toMulEquiv := e
      continuous_toFun := by
        apply Continuous.subtype_mk
        change Continuous fun u : B.unipotentSubgroup R => g * (u : GeneralLinear n R) * g⁻¹
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const
      continuous_invFun := by
        apply Continuous.subtype_mk
        change Continuous fun u : (B.unipotentSubgroup R).map (MulAut.conj g).toMonoidHom =>
          g⁻¹ * (u : GeneralLinear n R) * g
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const }
  exact (B.unipotentAmbientEquivContinuous R).trans f

@[simp]
theorem conjugatedRadicalEquiv_val (g : GeneralLinear n R) (U : Subgroup (GeneralLinear n R))
    (hU : (B.unipotentSubgroup R).map (MulAut.conj g).toMonoidHom = U)
    (u : B.unipotentRadical R) :
    (B.conjugatedRadicalEquiv R g U hU u : GeneralLinear n R) = g * u.val.val * g⁻¹ := by
  cases hU
  rfl

section Measure

variable [MeasurableSpace R] [MeasurableSpace (B.unipotentRadical R)]
  (g : GeneralLinear n R) (U : Subgroup (GeneralLinear n R))
  (hU : (B.unipotentSubgroup R).map (MulAut.conj g).toMonoidHom = U)
  [MeasurableSpace U]

/-- A scaled scalar entry measure transported to the conjugate of the upper radical. -/
def conjugatedRadicalMeasure (μ : Measure R) (c : ℝ≥0∞) : Measure U :=
  c • (B.radicalEntryMeasure R μ).map (B.conjugatedRadicalEquiv R g U hU)

variable [BorelSpace (B.unipotentRadical R)] [BorelSpace U]

/-- The ambient image of the transported measure uses ordinary matrix conjugation. -/
theorem map_conjugatedRadicalMeasure_val
    [MeasurableSpace (GeneralLinear n R)] [BorelSpace (GeneralLinear n R)]
    (μ : Measure R) (c : ℝ≥0∞) :
    (B.conjugatedRadicalMeasure R g U hU μ c).map Subtype.val =
      c • (B.radicalEntryMeasure R μ).map (fun u => g * u.val.val * g⁻¹) := by
  let e := B.conjugatedRadicalEquiv R g U hU
  have he : Measurable e := e.continuous.measurable
  have hval : Measurable (Subtype.val : U → GeneralLinear n R) :=
    continuous_subtype_val.measurable
  have hcomp : Subtype.val ∘ e = fun u => g * u.val.val * g⁻¹ :=
    funext (B.conjugatedRadicalEquiv_val R g U hU)
  rw [conjugatedRadicalMeasure, Measure.map_smul _ hval.aemeasurable,
    Measure.map_map hval he, hcomp]

variable [SecondCountableTopology R] [BorelSpace R]

/-- The transported measure of the integral part of the conjugate radical. -/
theorem conjugatedRadicalMeasure_integralSubgroup (O : Subring R)
    (hO : MeasurableSet (O : Set R))
    (hK : IsOpen (GeneralLinearGroup.integralSubgroup (Fin n) O : Set (GeneralLinear n R)))
    (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin n) O)
    (μ : Measure R) [SigmaFinite μ] (c : ℝ≥0∞) :
    B.conjugatedRadicalMeasure R g U hU μ c
      {u | (u : GeneralLinear n R) ∈ GeneralLinearGroup.integralSubgroup (Fin n) O} =
      c * μ (O : Set R) ^ B.radicalEntryDimension := by
  let K := GeneralLinearGroup.integralSubgroup (Fin n) O
  let e := B.conjugatedRadicalEquiv R g U hU
  have hpre : e ⁻¹' {u | (u : GeneralLinear n R) ∈ K} = {u | u.val.val ∈ K} := by
    ext u
    change (e u : GeneralLinear n R) ∈ K ↔ u.val.val ∈ K
    rw [conjugatedRadicalEquiv_val]
    constructor
    · intro hu
      simpa only [mul_assoc, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul, mul_inv_cancel,
        mul_one] using K.mul_mem (K.mul_mem (K.inv_mem hg) hu) hg
    · intro hu
      exact K.mul_mem (K.mul_mem hg hu) (K.inv_mem hg)
  have hs : MeasurableSet {u : U | (u : GeneralLinear n R) ∈ K} :=
    (hK.preimage continuous_subtype_val).measurableSet
  have he : Measurable e := e.continuous.measurable
  rw [conjugatedRadicalMeasure, Measure.smul_apply, smul_eq_mul, Measure.map_apply he hs, hpre,
    B.radicalEntryMeasure_integralSubgroup R O hO]

variable [LocallyCompactSpace R]

/-- The transported scalar entry measure is Haar when the scaling factor is positive and finite. -/
theorem conjugatedRadicalMeasure_isHaar (μ : Measure R) [μ.IsAddHaarMeasure]
    (c : ℝ≥0∞) (hc : c ≠ 0) (hc' : c ≠ ∞) :
    (B.conjugatedRadicalMeasure R g U hU μ c).IsHaarMeasure := by
  let ν := B.radicalBlockEntryMeasure R μ
  let (ij : B.UpperPair) : SigmaFinite (ν ij) :=
    inferInstanceAs (SigmaFinite (B.radicalBlockEntryMeasure R μ ij))
  let (ij : B.UpperPair) : (ν ij).IsAddHaarMeasure :=
    inferInstanceAs ((B.radicalBlockEntryMeasure R μ ij).IsAddHaarMeasure)
  let : (B.radicalEntryMeasure R μ).IsHaarMeasure := B.radicalCoordinateMeasure_isHaar R ν
  let e := B.conjugatedRadicalEquiv R g U hU
  let : ((B.radicalEntryMeasure R μ).map e).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map _ e
  exact Measure.IsHaarMeasure.smul _ hc hc'

/-- The scalar entry measure on the conjugate radical is right invariant. -/
theorem conjugatedRadicalMeasure_isMulRightInvariant (μ : Measure R) [μ.IsAddHaarMeasure]
    (c : ℝ≥0∞) : (B.conjugatedRadicalMeasure R g U hU μ c).IsMulRightInvariant := by
  let ν := B.radicalBlockEntryMeasure R μ
  let (ij : B.UpperPair) : SigmaFinite (ν ij) :=
    inferInstanceAs (SigmaFinite (B.radicalBlockEntryMeasure R μ ij))
  let (ij : B.UpperPair) : (ν ij).IsAddLeftInvariant :=
    inferInstanceAs ((B.radicalBlockEntryMeasure R μ ij).IsAddLeftInvariant)
  let : (B.radicalEntryMeasure R μ).IsMulRightInvariant :=
    B.radicalCoordinateMeasure_isMulRightInvariant R ν
  let e := B.conjugatedRadicalEquiv R g U hU
  have he : Measurable e := e.continuous.measurable
  have hright : ((B.radicalEntryMeasure R μ).map e).IsMulRightInvariant := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Measure.map_map (measurable_mul_const _) he]
    have hcomp : (· * e y) ∘ e = e ∘ (· * y) := funext fun a => (map_mul e a y).symm
    rw [hcomp, ← Measure.map_map he (measurable_mul_const _), map_mul_right_eq_self]
  unfold conjugatedRadicalMeasure
  infer_instance

end Measure

end Langlands.GeneralLinear.BlockShape
