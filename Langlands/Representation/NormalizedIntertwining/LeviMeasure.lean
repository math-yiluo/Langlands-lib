import Langlands.Representation.NormalizedIntertwining.WeylIwasawa
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity
import Langlands.Group.GL.ParabolicQuotient

/-! # A normalized two-sided Haar measure on the ambient Levi -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory
open scoped ENNReal

universe uF

section Factors

variable {R : Type uF} [Field R] [ValuativeRel R] [TopologicalSpace R]
  [IsNonarchimedeanLocalField R]

private local instance (r : ℕ) : MeasurableSpace (GeneralLinear r R) := borel _
private local instance (r : ℕ) : BorelSpace (GeneralLinear r R) := ⟨rfl⟩

private def factorHaar (r : ℕ) (hr : 0 < r) : Measure (GeneralLinear r R) := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ k => exact RankinSelberg.generalLinearHaar R k

private instance (r : ℕ) (hr : 0 < r) : (factorHaar (R := R) r hr).IsHaarMeasure := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ k => exact RankinSelberg.generalLinearHaar_isHaar R k

private instance (r : ℕ) (hr : 0 < r) : (factorHaar (R := R) r hr).IsMulRightInvariant := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ k => exact RankinSelberg.generalLinearHaar_isMulRightInvariant R k

end Factors

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape n)

/-- Take the product of the Haar measures on the Levi blocks, transport it
to the ambient Levi, and scale the integral part to have mass one. -/
def normalizedLeviMeasure :
    letI := T.topology
    letI : MeasurableSpace (B.leviSubgroup F.Carrier) := borel _
    Measure (B.leviSubgroup F.Carrier) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : MeasurableSpace (B.leviSubgroup F.Carrier) := borel _
  let (r : ℕ) : MeasurableSpace (GeneralLinear r F.Carrier) := borel _
  let ν := Measure.pi fun i => factorHaar (R := F.Carrier) (B.size i) (B.positive i)
  let μ := ν.map (B.leviEquiv F.Carrier)
  exact (μ {m | (m : GeneralLinear n F.Carrier) ∈ maximalCompact T n})⁻¹ • μ

/-- The normalized ambient Levi measure is both left Haar and right invariant. -/
theorem normalizedLeviMeasure_properties :
    letI := T.topology
    letI : MeasurableSpace (B.leviSubgroup F.Carrier) := borel _
    (normalizedLeviMeasure T B).IsHaarMeasure ∧
      (normalizedLeviMeasure T B).IsMulRightInvariant ∧
      normalizedLeviMeasure T B
        {m | (m : GeneralLinear n F.Carrier) ∈ maximalCompact T n} = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let (r : ℕ) : SecondCountableTopology (GeneralLinear r F.Carrier) :=
    T.generalLinearSecondCountableTopology r
  let (r : ℕ) : MeasurableSpace (GeneralLinear r F.Carrier) := borel _
  let (r : ℕ) : BorelSpace (GeneralLinear r F.Carrier) := ⟨rfl⟩
  let : MeasurableSpace (B.leviSubgroup F.Carrier) := borel _
  let : BorelSpace (B.leviSubgroup F.Carrier) := ⟨rfl⟩
  let (i : Fin B.length) : SecondCountableTopology (GeneralLinear (B.size i) F.Carrier) :=
    T.generalLinearSecondCountableTopology (B.size i)
  let (i : Fin B.length) : LocallyCompactSpace (GeneralLinear (B.size i) F.Carrier) :=
    T.generalLinearLocallyCompactSpace (B.size i)
  let (i : Fin B.length) : BorelSpace (GeneralLinear (B.size i) F.Carrier) := ⟨rfl⟩
  let : BorelSpace (B.Levi F.Carrier) := Pi.borelSpace
  let νi (i : Fin B.length) := factorHaar (R := F.Carrier) (B.size i) (B.positive i)
  let (i : Fin B.length) : (νi i).IsHaarMeasure :=
    inferInstanceAs ((factorHaar (R := F.Carrier) (B.size i) (B.positive i)).IsHaarMeasure)
  let (i : Fin B.length) : (νi i).IsMulRightInvariant := inferInstanceAs
    ((factorHaar (R := F.Carrier) (B.size i) (B.positive i)).IsMulRightInvariant)
  let (i : Fin B.length) : SigmaFinite (νi i) := inferInstance
  let ν := Measure.pi νi
  let : ν.IsHaarMeasure := Measure.pi.isHaarMeasure νi
  let : ν.IsMulRightInvariant := Measure.pi.isMulRightInvariant νi
  let e := B.leviEquivContinuous F.Carrier
  let μ := ν.map e
  let : μ.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map ν e
  have he : Measurable e := e.continuous.measurable
  let : μ.IsMulRightInvariant := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    have hcomp : (· * e y) ∘ e = e ∘ (· * y) :=
      funext fun a => (map_mul e a y).symm
    change (ν.map e).map (· * e y) = ν.map e
    rw [Measure.map_map (measurable_mul_const _) he, hcomp,
      ← Measure.map_map he (measurable_mul_const _), map_mul_right_eq_self]
  let K := maximalCompact T n
  let S : Set (B.leviSubgroup F.Carrier) := {m | (m : GeneralLinear n F.Carrier) ∈ K}
  have hK : IsOpen (K : Set (GeneralLinear n F.Carrier)) :=
    BaseChange.TwistedVanDijk.isOpen_integralGL n
  have hKc : IsCompact (K : Set (GeneralLinear n F.Carrier)) :=
    BaseChange.TwistedVanDijk.isCompact_integralGL n
  have hS : IsOpen S := hK.preimage continuous_subtype_val
  have hSc : IsCompact S := (B.isClosed_leviSubgroup F.Carrier).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage hKc
  have hm0 : μ S ≠ 0 := (hS.measure_pos μ ⟨1, K.one_mem⟩).ne'
  have hmT : μ S ≠ ∞ := hSc.measure_lt_top.ne
  change ((μ S)⁻¹ • μ).IsHaarMeasure ∧
    ((μ S)⁻¹ • μ).IsMulRightInvariant ∧ ((μ S)⁻¹ • μ) S = 1
  refine ⟨Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hmT)
    (ENNReal.inv_ne_top.mpr hm0), inferInstance, ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmT]

end Langlands.NormalizedIntertwining
