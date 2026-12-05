import Langlands.Representation.NormalizedIntertwining.WeylRadicalMeasures
import Langlands.Representation.NormalizedIntertwining.WeylIwasawa

/-! # Integral mass normalization of the two Weyl radicals -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory
open scoped ENNReal

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
  [MeasurableSpace F.Carrier]

/-- The reciprocal of the scalar product mass of the integral radical. -/
def radicalNormalizationScale (μ : Measure F.Carrier) : ℝ≥0∞ :=
  (μ (T.Integers : Set F.Carrier) ^ B.radicalEntryDimension)⁻¹

/-- The common scale makes the integral parts of both radicals have mass one.
The source and target measures are Haar, and the target measure is right invariant. -/
theorem normalizedRadicalMeasures_properties (μ : Measure F.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI (S : Subgroup (GeneralLinear n F.Carrier)) : MeasurableSpace S := borel _
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
    let d := radicalNormalizationScale T B μ
    let μU := sourceRadicalMeasure B σ μ d
    let μU' := targetRadicalMeasure B σ μ d
    μU.IsHaarMeasure ∧ μU'.IsHaarMeasure ∧ μU'.IsMulRightInvariant ∧
      μU {u | (u : GeneralLinear n F.Carrier) ∈ maximalCompact T n} = 1 ∧
      μU' {u | (u : GeneralLinear n F.Carrier) ∈ maximalCompact T n} = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  intro _ _
  let A := permutedShape B σ
  let A' := permutedShape A σ⁻¹
  let U := B.unipotentSubgroup F.Carrier
  let U' := targetRadical F B σ
  let O := T.Integers
  let K := maximalCompact T n
  let w := weylRepresentative (F := F) B σ
  let t := reverseWeylProduct (F := F) B σ
  let d := radicalNormalizationScale T B μ
  let (D : BlockShape n) : MeasurableSpace (D.unipotentRadical F.Carrier) := borel _
  let (D : BlockShape n) : BorelSpace (D.unipotentRadical F.Carrier) := ⟨rfl⟩
  let (S : Subgroup (GeneralLinear n F.Carrier)) : MeasurableSpace S := borel _
  let (S : Subgroup (GeneralLinear n F.Carrier)) : BorelSpace S := ⟨rfl⟩
  have hO : IsOpen (O : Set F.Carrier) :=
    (LocalFieldData.ofInstances F.Carrier).isOpen_integers
  have hOc : IsCompact (O : Set F.Carrier) :=
    (LocalFieldData.ofInstances F.Carrier).isCompact_integers
  have hK : IsOpen (K : Set (GeneralLinear n F.Carrier)) :=
    BaseChange.TwistedVanDijk.isOpen_integralGL n
  have hm0 : μ (O : Set F.Carrier) ≠ 0 :=
    (hO.measure_pos μ ⟨0, O.zero_mem⟩).ne'
  have hmT : μ (O : Set F.Carrier) ≠ ∞ := hOc.measure_lt_top.ne
  have hp0 : μ (O : Set F.Carrier) ^ B.radicalEntryDimension ≠ 0 := pow_ne_zero _ hm0
  have hpT : μ (O : Set F.Carrier) ^ B.radicalEntryDimension ≠ ∞ :=
    ENNReal.pow_ne_top hmT
  have hd0 : d ≠ 0 := ENNReal.inv_ne_zero.mpr hpT
  have hdT : d ≠ ∞ := ENNReal.inv_ne_top.mpr hp0
  have hprod : d * μ (O : Set F.Carrier) ^ B.radicalEntryDimension = 1 :=
    ENNReal.inv_mul_cancel hp0 hpT
  have hw : w ∈ K := weylRepresentative_mem_maximalCompact T B σ
  have ht : t ∈ K := K.mul_mem (weylRepresentative_mem_maximalCompact T A σ⁻¹) hw
  have hA : A.radicalEntryDimension = B.radicalEntryDimension :=
    B.radicalEntryDimension_permute σ⁻¹
  have hA' : A'.radicalEntryDimension = B.radicalEntryDimension :=
    congrArg BlockShape.radicalEntryDimension (permutedShape_reverse B σ)
  have hU : (A'.unipotentSubgroup F.Carrier).map (MulAut.conj t⁻¹).toMonoidHom = U := by
    rw [show A' = B from permutedShape_reverse B σ]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier
        ((B.leviSubgroup F.Carrier).inv_mem (reverseWeylProduct_mem_leviSubgroup B σ)))
  refine ⟨A'.conjugatedRadicalMeasure_isHaar F.Carrier t⁻¹ U hU μ d hd0 hdT,
    A.conjugatedRadicalMeasure_isHaar F.Carrier w⁻¹ U' rfl μ d hd0 hdT,
    A.conjugatedRadicalMeasure_isMulRightInvariant F.Carrier w⁻¹ U' rfl μ d, ?_, ?_⟩
  · have h := A'.conjugatedRadicalMeasure_integralSubgroup F.Carrier t⁻¹ U hU
      O hO.measurableSet hK (K.inv_mem ht) μ d
    rw [hA', hprod] at h
    exact h
  · have h := A.conjugatedRadicalMeasure_integralSubgroup F.Carrier w⁻¹ U' rfl
      O hO.measurableSet hK (K.inv_mem hw) μ d
    rw [hA, hprod] at h
    exact h

end Langlands.NormalizedIntertwining
