import Langlands.Covering.KazhdanPatterson.KPFiniteOrbitIsolation
import Langlands.Covering.KazhdanPatterson.KPTraceArchProduct
import Langlands.Covering.KazhdanPatterson.KPGlobalSummand

/-! # Nonzero cuspidal traces for the ordinary radial kernels -/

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

open Langlands.KazhdanPatterson KPArchRadial KPArchRadial.ComplexPlace
open NumberField (IsTotallyComplex)
open scoped Matrix.Norms.Operator
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency.types false

/-- All ordinary radial powers have smooth compact representatives. -/
theorem kpRadialKernels {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {r : ℕ}
    [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure] (n : ℕ) [NeZero n]
    (R : NumberField.InfinitePlace K → ℝ) :
    ∃ g : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1),
      ∀ j x, (g j).val.val x = archLinearPower μC n R j x := by
  have h (j : ℕ) := exists_archProductKernel (K := K) (r := r)
    (fun v => linearPower (IsTotallyComplex.isComplex v) μC n (R v) j)
    (fun v => (linearPower_input (IsTotallyComplex.isComplex v) μC n (R v) j).2.1)
    (fun v => (linearPower_input (IsTotallyComplex.isComplex v) μC n (R v) j).2.2)
  exact Classical.axiomOfChoice h

namespace RadialTensor
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
private theorem compactFullTest (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K n v))
    (a : ArchimedeanGL.SmoothCompactKernel K n) :
    Continuous (fullTest K n S Φ a) ∧ HasCompactSupport (fullTest K n S Φ a) := by
  let E := GeneralLinearGroupPoints.adelicHomeomorph K n
  let t := CompactSmoothAdelicGLTest.tensor K n a (finiteTest K n S Φ)
  exact ⟨(CompactSmoothAdelicGLTest.continuous K n t).comp E.continuous,
    (CompactSmoothAdelicGLTest.hasCompactSupport K n t).comp_homeomorph E.toHomeomorph⟩

private theorem bumpTensor (K : Type) [Field K] [NumberField K] (n : ℕ)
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
end RadialTensor

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

/-- The one varying finite place may be specified before choosing the radii. -/
def KPGlobalRadialTensorTraceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (r n : ℕ) [NeZero n]
    [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure]
    (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v))
    (v₀ w : FinitePlace K), v₀ ∈ S → w ∈ S → v₀ ≠ w →
    BaseChange.HasVanishingConstantTerms ⇑(Φ v₀) →
    (∀ v ∈ S, v ≠ w → ∀ᶠ g in 𝓝 (1 : FiniteLocalGL K (r+1) v),
      IsRegularElliptic g → KPMatrixOrbitalNonvanishing v (Φ v) g) →
    ∀ V ∈ 𝓝 (1 : FiniteLocalGL K (r+1) w),
    ∃ (R : NumberField.InfinitePlace K → ℝ) (a : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1))
      (F : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v)),
      (∀ j x, (a j).val.val x = archLinearPower μC n R j x) ∧
      (∀ v, v ≠ w → F v = Φ v) ∧
      (∀ g ∈ tsupport (F w : FiniteLocalGL K (r+1) w → ℂ), g ∈ V ∧ IsRegularElliptic g) ∧
      HasNonzeroCuspidalGlobalTestTrace K r S F (a 0)

theorem kpGlobalRadialTensorTrace : KPGlobalRadialTensorTraceStatement := by
  intro K _ _ _ r n _ _ _ μC _ S Φ v₀ w hv₀ hw hvw hcusp horb V hV
  let P := fun (v : FinitePlace K) (g : FiniteLocalGL K (r+1) v) =>
    (v ≠ w → KPMatrixOrbitalNonvanishing v (Φ v) g) ∧ (∀ h : v = w, (h ▸ g) ∈ interior V)
  have hP (v : FinitePlace K) (hv : v ∈ S) : ∀ᶠ g in 𝓝 (1 : FiniteLocalGL K (r+1) v),
      IsRegularElliptic g → P v g := by
    by_cases h : v = w
    · subst v
      exact Filter.eventually_of_mem (interior_mem_nhds.mpr hV) fun g hg _ =>
        ⟨fun hn => False.elim (hn rfl),fun _ => hg⟩
    exact (horb v hv h).mono fun g hg he => ⟨fun _ => hg he,fun h' => False.elim (h h')⟩
  obtain ⟨q,_,hloc,hint⟩ := kpRegularRationalOrbit K (r+1) (Nat.succ_pos r) S P hP
  let x₀ := AdelicGL.infinite K (r+1) (AdelicGL.rational K (r+1) q)
  obtain ⟨R,hR⟩ := exists_archLinearPower_pos μC n (isCompact_singleton (x := x₀))
  obtain ⟨g,hg⟩ := kpRadialKernels μC n R
  let a := g 0
  have hnn (x) : IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K (r+1) a x) := by
    rw [ArchimedeanGL.kernelToContinuousMap_apply,hg]
    exact archLinearPower_nonneg μC n R 0 x
  have hpos : 0 < (ArchimedeanGL.kernelToContinuousMap K (r+1) a x₀).re := by
    rw [ArchimedeanGL.kernelToContinuousMap_apply,hg]
    exact hR 0 x₀ rfl
  let T := Gm (Spec (CommRingCat.of K))
  let i : T.toGrp ⟶ GLₙ := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
  have hG := GroupScheme.isConnectedReductive_generalLinear K (Fin (r + 1))
  let : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) K
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant :=
    normOneHaarRightInvariant K GLₙ hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of K))
  have hc : IsCentral i := hs.isCentralSplitTorus.2
  let E := GeneralLinearGroupPoints.adelicHomeomorph K (r+1)
  let H := normOneSubgroup K GLₙ
  let Γ := rationalNormOneSubgroup K GLₙ
  let ρA := normalizedPositiveHaarMeasure K GLₙ T i hi PUnit e hc
  let j := GeneralLinearGroupPoints.rationalEquiv K (r+1)
  let q₀ : RationalGroupPoints K GLₙ := j.symm q
  have hq₀ : GeneralLinearGroupPoints.rationalEquiv K (r+1) q₀ = q := j.apply_symm_apply q
  let r₀ : Γ := ⟨rationalNormOne K GLₙ q₀, q₀, rfl⟩
  have hEr : E ((r₀ : H) : AdelicGroupPoints K GLₙ) = AdelicGL.rational K (r+1) q := by
    change E (AdelicGroupPoints.rational K GLₙ q₀) = _
    rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, hq₀]
  let qm (v : FinitePlace K) := Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q
  have hcomp (v : FinitePlace K) : FiniteAdelicGL.localProjection K (r+1) v
      (AdelicGL.finite K (r+1) (E ((r₀ : H) : AdelicGroupPoints K GLₙ))) = qm v := by
    rw [hEr]
    exact localProjection_finite_rational K (r+1) v q
  have hproj (v : FinitePlace K) : localMatrixHomeomorph K (r+1) v
      (normOneFinitePlaceProjection K GLₙ v (r₀ : H)) = qm v :=
    (finiteComponent_adelicHomeomorph K (r+1) v _).symm.trans (hcomp v)
  have hRE : IsRegularElliptic (FiniteAdelicGL.localProjection K (r+1) v₀
      (AdelicGL.finite K (r+1) (E ((r₀ : H) : AdelicGroupPoints K GLₙ)))) := by
    rw [hcomp v₀]
    exact (hloc v₀ hv₀).1
  obtain ⟨F,hF,hFw,hFs,hiso⟩ := kpFiniteOrbitIsolation K (r+1) T i hi PUnit e S Φ a w hw q₀
    (by rw [hq₀]; exact (hloc w hw).1) (interior V) isOpen_interior
    (by rw [hq₀]; exact (hloc w hw).2.2 rfl)
  rw [hq₀] at hFw
  have hlocF (v : FinitePlace K) (hv : v ∈ S) : KPMatrixOrbitalNonvanishing v (F v) (qm v) := by
    by_cases h : v = w
    · subst v
      exact hFw
    rw [hF v h]
    exact (hloc v hv).2.1 h
  obtain ⟨h,htc,hcus⟩ := kpCuspidalTensorTraceClass K (r+1) (Nat.succ_pos r) parabolicDynamic hG
    T i hi PUnit e hc S F a v₀ hv₀ (by rw [hF v₀ hvw]; exact hcusp)
  refine ⟨R,g,F,hg,hF,fun z hz => ⟨interior_subset (hFs z hz).1,(hFs z hz).2⟩,h,htc,hcus,?_⟩
  let fC : C_c(AdelicGroupPoints K GLₙ, ℂ) := ⟨⟨fullTest K (r+1) S F a,
    (RadialTensor.compactFullTest K (r+1) S F a).1⟩, (RadialTensor.compactFullTest K (r+1) S F a).2⟩
  have hcomm := generalLinearRegularCentralizerCommutative K (r+1) v₀ r₀ hRE
  obtain ⟨d⟩ := nonempty_twistedGeometricMeasures_of_commutative (Γ := Γ)
    (θ := MonoidHom.id H) (δ := (r₀ : H)) (μG := (Measure.haar : Measure H))
    (isDiscrete_rationalNormOneSubgroup K GLₙ) continuous_id hcomm
  obtain ⟨hfin, htr⟩ := kpSingleRationalOrbitTrace K (r+1) T i hi PUnit e hc fC h htc v₀ r₀ hRE d (hiso ρA)
  have := d.rightInvariant
  have := d.finiteOnCompacts
  have := d.openPos
  let instM (v : FinitePlace K) : MeasurableSpace (PlaceGroupPoints K GLₙ (.inr v)) := borel _
  have instB (v : FinitePlace K) : BorelSpace (PlaceGroupPoints K GLₙ (.inr v)) := ⟨rfl⟩
  have hlocal (v : FinitePlace K) (hv : v ∈ S) : LocalOrbitalNonvanishingAt K GLₙ v
      (normOneFinitePlaceProjection K GLₙ v (r₀ : H)) (fun y => F v (localMatrixHomeomorph K (r+1) v y)) := by
    exact localOrbitalNonvanishingAt_of_matrix K (r+1) v (F v)
      (normOneFinitePlaceProjection K GLₙ v (r₀ : H))
      (by rw [hproj]; exact (hloc v hv).1.isRegularSemisimple)
      (by rw [hproj]; exact hlocF v hv)
  obtain ⟨B, hb, hbx⟩ := RadialTensor.bumpTensor K (r+1) S q hint a hnn hpos _ hEr
  let bC : C_c(AdelicGroupPoints K GLₙ, ℂ) := ⟨⟨fullTest K (r+1) S B a,
    (RadialTensor.compactFullTest K (r+1) S B a).1⟩, (RadialTensor.compactFullTest K (r+1) S B a).2⟩
  have hInt := (generalLinearEllipticCentralizer K (r+1) v₀ r₀ hRE d.centralizer d.orbital
    d.rational d.orbital_compatible d.rational_compatible).2
  have hO : twistedOrbitalIntegral (MonoidHom.id H) (r₀ : H) d.orbital
      (normOnePositiveAverage K GLₙ T i ρA (fullTest K (r+1) S F a)) ≠ 0 := by
    rw [fullTest_eq_finitePlaceTensor]
    refine kpFinitePlaceOrbital K GLₙ T i hi PUnit e hc (r₀ : H) (MonoidHom.id H) rfl hcomm
      d.centralizer d.orbital d.orbital_compatible S _ (fun v y => B v (localMatrixHomeomorph K (r+1) v y)) _
      (fullTestOutside_mul_finitePlacePointInclusion K (r+1) S a) hlocal ?_
    rw [← fullTest_eq_finitePlaceTensor K (r+1) S B a]
    exact normOnePositiveAverage_orbitalIntegral_ne_zero K GLₙ T i hi PUnit e hc bC
      (fun g => (hb g).1) (r₀ : H) hbx d.centralizer d.orbital d.orbital_compatible hInt
  have hrat : d.rational Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr d.rational_compatible.nonzero
  change operatorTrace (haarQuotientL2IntegratedAction K GLₙ T i hi PUnit e hc Measure.haar fC h) ≠ 0
  rw [htr]
  unfold TwistedGeometricMeasures.term
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hrat, hfin⟩)) hO

#check KPGlobalRadialTensorTraceStatement
end Langlands.TraceFormula
