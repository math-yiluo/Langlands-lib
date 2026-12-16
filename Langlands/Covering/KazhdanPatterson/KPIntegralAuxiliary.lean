import Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair
import Langlands.Covering.KazhdanPatterson.KPAffineUnitTrace
import Langlands.Covering.KazhdanPatterson.KPFiniteAuxiliary
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Two finite auxiliary places with integral trace ratios -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear BaseChange IsDedekindDomain NumberField JacquetLanglands MeasureTheory HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity KTheory LocalField ValuativeRel AffineGeneric Filter
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {K : Type} [Field K] [NumberField K] {n m : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (m+1) c)

/-- A tame supercuspidal component with trivial scalar action and an integral pair. -/
def IntegralAuxiliary (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  HeightOneSpectrum.adicAbv K v (n : K) = 1 ∧
    ∃ t : C.Component v, IsSupercuspidal t.π.representation ∧ t.ω = 1 ∧
      ∃ x : (C.tracePlace t).Test, (C.tracePlace t).IntegralPair x

open scoped KPTracePlace in
set_option maxHeartbeats 2000000 in
theorem integralAuxiliary_of_tame (hm : 0 < m) (v : HeightOneSpectrum (𝓞 K))
    (hv : HeightOneSpectrum.adicAbv K v (n : K) = 1) : C.IntegralAuxiliary v := by
  let E := (HeightOneSpectrum.adicAbv K v).Completion
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let : MeasurableSpace (GeneralLinear (m+1) E) := borel _
  have : BorelSpace (GeneralLinear (m+1) E) := ⟨rfl⟩
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  obtain ⟨ϖ,hϖ⟩ := Iwasawa.exists_isUniformizingElement E
  let := Fintype.ofFinite (Residue E)
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (k := Residue E)
  obtain ⟨π,hi,hsc,hact,hs,ht⟩ := kpAffineUnitTrace hm hϖ hψ
  let t : C.Component v := ⟨D,π,hs,hi,1,hact,fun _ => rfl⟩
  refine ⟨hv,t,hsc,rfl,?_⟩
  have hμ (p : KPTracePlace m n c) : p.μ.IsHaarMeasure := inferInstance
  exact kpAffineIntegralPair (C.tracePlace t) (kpFiniteAuxiliary_abs v hv) rfl hϖ hψ
    (@ht (C.tracePlace t).μ (hμ _))

theorem exists_integralAuxiliary (hm : 0 < m) {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) :
    ∃ v ∉ T, C.IntegralAuxiliary v := by
  have : Infinite (HeightOneSpectrum (𝓞 K)) := Global.numberField_finitePlaces_infinite K
  have h : ∀ᶠ v in cofinite, v ∉ T := eventually_cofinite.mpr (by simpa using hT)
  obtain ⟨v,hv,ht⟩ := (h.and (eventually_adicAbv_eq_one (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : K) ≠ 0))).exists
  exact ⟨v,hv,C.integralAuxiliary_of_tame hm v ht⟩

/-- Two distinct auxiliary places may be kept away from any prescribed finite set. -/
def IntegralAuxiliaryStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n m : ℕ} [NeZero n] {c : ℤ}
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (m+1) c),
    0 < m → ∀ T : Set (HeightOneSpectrum (𝓞 K)), T.Finite →
    ∃ v ∉ T, ∃ w ∉ T, v ≠ w ∧ C.IntegralAuxiliary v ∧ C.IntegralAuxiliary w

theorem integralAuxiliary : IntegralAuxiliaryStatement := by
  intro K _ _ n m _ c hζ C hm T hT
  obtain ⟨v,hv,ha⟩ := C.exists_integralAuxiliary hm hT
  obtain ⟨w,hw,hb⟩ := C.exists_integralAuxiliary hm (hT.insert v)
  exact ⟨v,hv,w,fun h => hw (.inr h),fun he => hw (.inl he.symm),ha,hb⟩

#check IntegralAuxiliaryStatement
end Langlands.KazhdanPatterson.KPTraceCoverData
