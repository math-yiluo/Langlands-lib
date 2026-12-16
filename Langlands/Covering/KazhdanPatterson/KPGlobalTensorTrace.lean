import Langlands.Covering.KazhdanPatterson.KPNormOneTensor
import Langlands.Covering.KazhdanPatterson.KPRegularRationalOrbit
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceOrbital
import Langlands.Covering.KazhdanPatterson.KPSingleRationalOrbitTrace
import Langlands.Covering.KazhdanPatterson.KPCuspidalTensorTraceClass

/-! # Nonzero cuspidal trace with a fixed set of prescribed finite factors -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported ENNReal Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.HarmonicAnalysis
open Langlands.Analysis.OperatorIdeals Langlands.Analysis
open Langlands.QuotientIntegration Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open GlobalizationTensor
attribute [local instance] globalTestIsAffine globalTestSmooth
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- Nonzero orbital integral in matrix coordinates for any compatible measures. -/
def KPMatrixOrbitalNonvanishing {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : FinitePlace K) (φ : SchwartzBruhat (FiniteLocalGL K n v)) (g : FiniteLocalGL K n v) : Prop :=
  letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  haveI : IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
  letI : MeasurableSpace (GeneralLinear n (v.adicCompletion K)) := borel _
  haveI : BorelSpace (GeneralLinear n (v.adicCompletion K)) := ⟨rfl⟩
  haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) n
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n
  ∀ (μF : Measure (GeneralLinear n (v.adicCompletion K))) [μF.IsHaarMeasure]
    (μg : Measure (BaseChange.glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
    (νg : Measure (LeftQuotient (BaseChange.glCentralizer g))),
    IsCompatible (BaseChange.glCentralizer g) μF μg νg → orbitalIntegral g νg φ ≠ 0

private theorem kpCompactFullTest (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K n v))
    (a : ArchimedeanGL.SmoothCompactKernel K n) :
    Continuous (fullTest K n S Φ a) ∧ HasCompactSupport (fullTest K n S Φ a) := by
  let E := GeneralLinearGroupPoints.adelicHomeomorph K n
  let t := CompactSmoothAdelicGLTest.tensor K n a (finiteTest K n S Φ)
  exact ⟨(CompactSmoothAdelicGLTest.continuous K n t).comp E.continuous,
    (CompactSmoothAdelicGLTest.hasCompactSupport K n t).comp_homeomorph E.toHomeomorph⟩

private theorem kpBumpTensor (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (FinitePlace K)) (q : RationalGL K n)
    (hint : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q ∈
      FiniteAdelicGL.localIntegral K n v)
    (a : ArchimedeanGL.SmoothCompactKernel K n)
    (hnn : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n a g))
    (hpos : 0 < (ArchimedeanGL.kernelToContinuousMap K n a
      (AdelicGL.infinite K n (AdelicGL.rational K n q))).re)
    (x : AdelicGroupPoints K GLₙ)
    (hx : GeneralLinearGroupPoints.adelicHomeomorph K n x = AdelicGL.rational K n q) :
    ∃ B : ∀ v, SchwartzBruhat (FiniteLocalGL K n v),
      (∀ y, IsNonnegReal (fullTest K n S B a y)) ∧ 0 < (fullTest K n S B a x).re := by
  let g := AdelicGL.rational K n q
  have hB (v : FinitePlace K) : ∃ U : Set (FiniteLocalGL K n v), IsCompact U ∧
      IsClopen U ∧ finiteComponent K n v g ∈ U := by
    let e := Homeomorph.mulLeft (finiteComponent K n v g)⁻¹
    let J := FiniteAdelicGL.localIntegral K n v
    refine ⟨e ⁻¹' (J : Set _), e.isCompact_preimage.mpr
      (FiniteAdelicGL.isCompact_localIntegral K n v), ?_, ?_⟩
    · exact ⟨J.isClosed.preimage e.continuous, J.isOpen.preimage e.continuous⟩
    · change (finiteComponent K n v g)⁻¹ * finiteComponent K n v g ∈ J
      rw [inv_mul_cancel]
      exact J.one_mem
  choose U hUc hU hmem using hB
  let B (v : FinitePlace K) : SchwartzBruhat (FiniteLocalGL K n v) :=
    Hecke.TestFunction.characteristic (hU v) (hUc v)
  have hb (v : FinitePlace K) : B v (finiteComponent K n v g) = 1 :=
    Set.indicator_of_mem (hmem v) _
  have haway : awayComponent K n S g ∈ FiniteAdelicGL.awayIntegral K n (· ∈ S) := by
    rw [FiniteAdelicGL.mem_awayIntegral]
    intro v
    change FiniteAdelicGL.localProjection K n v.val
      (AdelicGL.finite K n (AdelicGL.rational K n q)) ∈ _
    rw [localProjection_finite_rational]
    exact hint v.val v.property
  refine ⟨B, ?_, ?_⟩
  · intro y
    unfold fullTest
    rw [adelicTestTensor_finiteTest]
    exact (hnn _).mul ((isNonnegReal_prod _ _ fun v _ =>
      isNonnegReal_characteristic (hU v.val) (hUc v.val) _).mul (isNonnegReal_indicator _ _))
  · unfold fullTest
    rw [hx, adelicTestTensor_finiteTest, Finset.prod_eq_one (fun v _ => hb v.val),
      awayCharacteristic_of_mem K n S haway, mul_one, mul_one]
    exact hpos

/-- No enlargement of the prescribed finite set is required. The test at one
place must be cuspidal, and all tests on the set must have nonvanishing
elliptic orbital integrals near one and support on determinant units. -/
def KPGlobalTensorTraceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
    ∀ (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive GLₙ)
      (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
      (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
      (I : Type) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
      (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
      (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K n v))
      (v₀ : FinitePlace K), v₀ ∈ S → BaseChange.HasVanishingConstantTerms ⇑(Φ v₀) →
      (∀ v ∈ S, ∀ g, Φ v g ≠ 0 → ‖g.val.det‖ = 1) →
      (∀ v ∈ S, ∀ᶠ g in 𝓝 (1 : FiniteLocalGL K n v),
        IsRegularElliptic g → KPMatrixOrbitalNonvanishing v (Φ v) g) →
      ∃ (a : ArchimedeanGL.SmoothCompactKernel K n)
        (h : Integrable (fullTest K n S Φ a) (Measure.haar : Measure (AdelicGroupPoints K GLₙ))),
        IsTraceClass (haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar _ h) ∧
        (∀ x, haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar _ h x ∈
          fullAEL2CuspidalSubmodule K GLₙ hPD hG T i hi I e hc) ∧
        operatorTrace (haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar _ h) ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem kpGlobalTensorTrace : KPGlobalTensorTraceStatement := by
  intro K _ _ n hn hPD hG T i hi _ I _ e hc _ S Φ v₀ hv₀ hcusp hdet horb
  let E := GeneralLinearGroupPoints.adelicHomeomorph K n
  let H := normOneSubgroup K GLₙ
  let Γ := rationalNormOneSubgroup K GLₙ
  let ρA := normalizedPositiveHaarMeasure K GLₙ T i hi I e hc
  obtain ⟨q, hq, hloc, hint⟩ := KazhdanPatterson.kpRegularRationalOrbit K n hn S
    (fun v => KPMatrixOrbitalNonvanishing v (Φ v)) horb
  let j := GeneralLinearGroupPoints.rationalEquiv K n
  let q₀ : RationalGroupPoints K GLₙ := j.symm q
  have hq₀ : GeneralLinearGroupPoints.rationalEquiv K n q₀ = q := j.apply_symm_apply q
  let r₀ : Γ := ⟨rationalNormOne K GLₙ q₀, q₀, rfl⟩
  have hEr : E ((r₀ : H) : AdelicGroupPoints K GLₙ) = AdelicGL.rational K n q := by
    change E (AdelicGroupPoints.rational K GLₙ q₀) = _
    rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, hq₀]
  let qm (v : FinitePlace K) := Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q
  have hcomp (v : FinitePlace K) : FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (E ((r₀ : H) : AdelicGroupPoints K GLₙ))) = qm v := by
    rw [hEr]
    exact localProjection_finite_rational K n v q
  have hproj (v : FinitePlace K) : localMatrixHomeomorph K n v
      (normOneFinitePlaceProjection K GLₙ v (r₀ : H)) = qm v :=
    (finiteComponent_adelicHomeomorph K n v _).symm.trans (hcomp v)
  have hRE : IsRegularElliptic (FiniteAdelicGL.localProjection K n v₀
      (AdelicGL.finite K n (E ((r₀ : H) : AdelicGroupPoints K GLₙ)))) := by
    rw [hcomp v₀]
    exact (hloc v₀ hv₀).1
  have hRS : IsRegularSemisimple (GeneralLinearGroupPoints.rationalEquiv K n q₀) := by
    rw [hq₀]
    exact isRegularSemisimple_of_map q (hloc v₀ hv₀).1.isRegularSemisimple
  obtain ⟨a, hnn, hpos, hiso⟩ := kpArchimedeanOrbitIsolation K n T i hi I e q₀ hRS
    (finiteTest K n S Φ) (by rw [hq₀]; exact kpNormOneTensor K n q hq S Φ hdet)
  rw [hq₀] at hpos
  obtain ⟨h, htc, hcus⟩ := kpCuspidalTensorTraceClass K n hn hPD hG T i hi I e hc S Φ a v₀ hv₀ hcusp
  refine ⟨a, h, htc, hcus, ?_⟩
  let fC : C_c(AdelicGroupPoints K GLₙ, ℂ) := ⟨⟨fullTest K n S Φ a,
    (kpCompactFullTest K n S Φ a).1⟩, (kpCompactFullTest K n S Φ a).2⟩
  have hcomm := generalLinearRegularCentralizerCommutative K n v₀ r₀ hRE
  obtain ⟨d⟩ := nonempty_twistedGeometricMeasures_of_commutative (Γ := Γ)
    (θ := MonoidHom.id H) (δ := (r₀ : H)) (μG := (Measure.haar : Measure H))
    (isDiscrete_rationalNormOneSubgroup K GLₙ) continuous_id hcomm
  obtain ⟨hfin, htr⟩ := kpSingleRationalOrbitTrace K n T i hi I e hc fC h htc v₀ r₀ hRE d (hiso ρA)
  have := d.rightInvariant
  have := d.finiteOnCompacts
  have := d.openPos
  let instM (v : FinitePlace K) : MeasurableSpace (PlaceGroupPoints K GLₙ (.inr v)) := borel _
  have instB (v : FinitePlace K) : BorelSpace (PlaceGroupPoints K GLₙ (.inr v)) := ⟨rfl⟩
  have hlocal (v : FinitePlace K) (hv : v ∈ S) : LocalOrbitalNonvanishingAt K GLₙ v
      (normOneFinitePlaceProjection K GLₙ v (r₀ : H)) (fun y => Φ v (localMatrixHomeomorph K n v y)) := by
    exact localOrbitalNonvanishingAt_of_matrix K n v (Φ v)
      (normOneFinitePlaceProjection K GLₙ v (r₀ : H))
      (by rw [hproj]; exact (hloc v hv).1.isRegularSemisimple)
      (by rw [hproj]; exact (hloc v hv).2)
  obtain ⟨B, hb, hbx⟩ := kpBumpTensor K n S q hint a hnn hpos _ hEr
  let bC : C_c(AdelicGroupPoints K GLₙ, ℂ) := ⟨⟨fullTest K n S B a,
    (kpCompactFullTest K n S B a).1⟩, (kpCompactFullTest K n S B a).2⟩
  have hInt := (generalLinearEllipticCentralizer K n v₀ r₀ hRE d.centralizer d.orbital
    d.rational d.orbital_compatible d.rational_compatible).2
  have hO : twistedOrbitalIntegral (MonoidHom.id H) (r₀ : H) d.orbital
      (normOnePositiveAverage K GLₙ T i ρA (fullTest K n S Φ a)) ≠ 0 := by
    rw [fullTest_eq_finitePlaceTensor]
    refine kpFinitePlaceOrbital K GLₙ T i hi I e hc (r₀ : H) (MonoidHom.id H) rfl hcomm
      d.centralizer d.orbital d.orbital_compatible S _ (fun v y => B v (localMatrixHomeomorph K n v y)) _
      (fullTestOutside_mul_finitePlacePointInclusion K n S a) hlocal ?_
    rw [← fullTest_eq_finitePlaceTensor K n S B a]
    exact normOnePositiveAverage_orbitalIntegral_ne_zero K GLₙ T i hi I e hc bC
      (fun g => (hb g).1) (r₀ : H) hbx d.centralizer d.orbital d.orbital_compatible hInt
  have hrat : d.rational Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr d.rational_compatible.nonzero
  change operatorTrace (haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar fC h) ≠ 0
  rw [htr]
  unfold TwistedGeometricMeasures.term
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hrat, hfin⟩)) hO

end Langlands.TraceFormula
