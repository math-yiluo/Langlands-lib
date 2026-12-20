import Langlands.Covering.KazhdanPatterson.KPRadialGlobalization
import Langlands.Covering.KazhdanPatterson.KPIsolateWithCutoff

/-! # Radial globalization retaining the test at the isolating place -/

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

open private RadialTensor.compactFullTest RadialTensor.bumpTensor from
  Langlands.Covering.KazhdanPatterson.KPGlobalRadialTensorTrace
open private discrete_of_elliptic_test from Langlands.Covering.KazhdanPatterson.KPRadialGlobalization

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

/-- Orbit isolation with a condition on the final test at the varying place. -/
def KPRadialCutoffTraceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (r n : ℕ) [NeZero n]
    [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure]
    (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v))
    (v₀ w : FinitePlace K), v₀ ∈ S → w ∈ S → v₀ ≠ w →
    BaseChange.HasVanishingConstantTerms ⇑(Φ v₀) →
    (∀ v ∈ S, v ≠ w → ∀ᶠ g in 𝓝 (1 : FiniteLocalGL K (r+1) v),
      IsRegularElliptic g → KPMatrixOrbitalNonvanishing v (Φ v) g) →
    ∀ Q : SchwartzBruhat (FiniteLocalGL K (r+1) w) → Prop, KPAdmitsEllipticCutoffs w Q →
    ∃ (R : NumberField.InfinitePlace K → ℝ) (a : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1))
      (F : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v)),
      (∀ j x, (a j).val.val x = archLinearPower μC n R j x) ∧
      (∀ v, v ≠ w → F v = Φ v) ∧ Q (F w) ∧
      (∀ g ∈ tsupport (F w : FiniteLocalGL K (r+1) w → ℂ), IsRegularElliptic g) ∧
      HasNonzeroCuspidalGlobalTestTrace K r S F (a 0)

theorem kpRadialCutoffTrace : KPRadialCutoffTraceStatement := by
  intro K _ _ _ r n _ _ _ μC _ S Φ v₀ w hv₀ hw hvw hcusp horb Q hQ
  let P := fun (v : FinitePlace K) (g : FiniteLocalGL K (r+1) v) =>
    v ≠ w → KPMatrixOrbitalNonvanishing v (Φ v) g
  have hP (v : FinitePlace K) (hv : v ∈ S) : ∀ᶠ g in 𝓝 (1 : FiniteLocalGL K (r+1) v),
      IsRegularElliptic g → P v g := by
    by_cases h : v = w
    · exact Filter.Eventually.of_forall fun _ _ hn => False.elim (hn h)
    exact (horb v hv h).mono fun _ hg he _ => hg he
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
  obtain ⟨F,hF,hQF,hFw,hFs,hiso⟩ := kpIsolateWithCutoff K (r+1) T i hi PUnit e S Φ a w hw Q hQ q₀
    (by rw [hq₀]; exact (hloc w hw).1) Set.univ isOpen_univ (Set.mem_univ _)
  rw [hq₀] at hFw
  have hlocF (v : FinitePlace K) (hv : v ∈ S) : KPMatrixOrbitalNonvanishing v (F v) (qm v) := by
    by_cases h : v = w
    · subst v
      exact hFw
    rw [hF v h]
    exact (hloc v hv).2 h
  obtain ⟨h,htc,hcus⟩ := kpCuspidalTensorTraceClass K (r+1) (Nat.succ_pos r) parabolicDynamic hG
    T i hi PUnit e hc S F a v₀ hv₀ (by rw [hF v₀ hvw]; exact hcusp)
  refine ⟨R,g,F,hg,hF,hQF,fun z hz => (hFs z hz).2,h,htc,hcus,?_⟩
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

#check KPRadialCutoffTraceStatement

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.HarmonicAnalysis GlobalizationTensor
open scoped CategoryTheory.MonObj PlaceCompletion Classical
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    MeasurableSpace (FiniteLocalGL K n w) := borel _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    BorelSpace (FiniteLocalGL K n w) := ⟨rfl⟩

open DiscreteSeriesSelection Langlands.JacquetLanglands Langlands.GeneralLinear

/-- The extra discrete component detects a test satisfying the prescribed condition. -/
def KPRadialCutoffGlobalizationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (r n : ℕ) [NeZero n] [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure]
    {J : Type} [Fintype J] (v : J → FinitePlace K), Function.Injective v →
    ∀ (V : J → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (ρ : ∀ j, Representation ℂ (FiniteLocalGL K (r + 1) (v j)) (V j)),
      (∀ j, (ρ j).IsIrreducible) → (∀ j,
        letI : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
        haveI : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
          (CompletionPadic.topologicalData (v j)).localField
        IsSquareIntegrable (ρ j)) →
      (∃ j, IsSupercuspidal (ρ j)) →
    ∀ w : FinitePlace K, w ∉ Set.range v →
    ∀ Q : SchwartzBruhat (FiniteLocalGL K (r+1) w) → Prop, KPAdmitsEllipticCutoffs w Q →
    ∃ (S : KPLinearIndex K r) (D : CuspidalSpectralPresentation.{0,0} S.val)
      (R : NumberField.InfinitePlace K → ℝ) (a : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1))
      (hD : ∀ u, (D.localComponent u).IsIrreducible ∧ (D.localComponent u).IsAdmissible),
      (∀ j x, (a j).val.val x = archLinearPower μC n R j x) ∧
      operatorTrace (kpLinearInfiniteOperator S (a 0)) ≠ 0 ∧ HasUnitaryCentralCharacter S.val ∧
      (∀ u ∉ insert w (Set.range v), ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) u, S.val.realization.localRepresentation u k φ = φ) ∧
      (letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
       haveI : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
       IsSquareIntegrable (D.localComponent w).representation ∧
       (haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r+1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r+1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r+1)
        ∃ φ : SchwartzBruhat (FiniteLocalGL K (r+1) w), Q φ ∧
          ∃ (ν : Measure (FiniteLocalGL K (r+1) w)) (_ : ν.IsHaarMeasure),
            Character.distribution ν (D.localComponent w).representation (hD w).2 φ ≠ 0)) ∧
      ∀ j, ∃ χ : ((v j).adicCompletion K)ˣ →* ℂˣ,
        (∀ t : ((v j).adicCompletion K)ˣ, Valued.v (t : (v j).adicCompletion K) = 1 → χ t = 1) ∧
        (∀ t : ((v j).adicCompletion K)ˣ, ‖(χ t : ℂ)‖ = 1) ∧
        Nonempty ((twist (χ.comp GeneralLinear.determinant) (ρ j)).Equiv
          (D.localComponent (v j)).representation)

theorem kpRadialCutoffGlobalization : KPRadialCutoffGlobalizationStatement := by
  intro K _ _ _ _ r n _ _ _ μC _ J _ v hv V _ _ ρ hiρ hsρ hsc w hw Q hQ
  obtain ⟨j₀, hj₀⟩ := hsc
  have hloc : ∀ j, ∃ φ : SchwartzBruhat (FiniteLocalGL K (r + 1) (v j)),
      IsKPSelectionTest (v j) r (ρ j) φ ∧ (j = j₀ → BaseChange.HasVanishingConstantTerms ⇑φ) := by
    intro j
    let : ValuativeRel ((v j).adicCompletion K) := (CompletionPadic.topologicalData (v j)).valuativeRel
    have : IsNonarchimedeanLocalField ((v j).adicCompletion K) :=
      (CompletionPadic.topologicalData (v j)).localField
    have ha := (hsρ j).isAdmissible
    by_cases h : j = j₀
    · subst j
      obtain ⟨φ, hφ, hc⟩ := kpSupercuspidalSelection K (v j₀) r (V j₀) (ρ j₀) ha
        (hiρ j₀) (hsρ j₀) hj₀
      exact ⟨φ, hφ, fun _ => hc⟩
    · obtain ⟨φ, hφ⟩ := kpDiscreteSeriesSelection (v j) r (V j) (ρ j) ha (hiρ j) (hsρ j)
      exact ⟨φ, hφ, fun he => False.elim (h he)⟩
  choose f hf hcusp using hloc
  have hext : ∀ w, ∃ φ : SchwartzBruhat (FiniteLocalGL K (r + 1) w),
      ∀ j, ∀ h : w = v j, (h ▸ φ) = f j := by
    intro w
    by_cases hw : w ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hw
      refine ⟨f j, fun k hk => ?_⟩
      obtain rfl := hv hk
      rfl
    · exact ⟨0, fun j h => False.elim (hw ⟨j, h.symm⟩)⟩
  choose Φ hΦ using hext
  have heq (j : J) : Φ (v j) = f j := hΦ (v j) j rfl
  let T := insert w (Finset.univ.image v)
  have hT (u) : u ∈ T ↔ u ∈ insert w (Set.range v) := by simp [T, Set.mem_range]
  have hj (j : J) : v j ∈ T := (hT _).mpr (.inr ⟨j,rfl⟩)
  have hn (j : J) : v j ≠ w := fun he => hw ⟨j,he⟩
  have horb : ∀ u ∈ T, u ≠ w → ∀ᶠ g in nhds (1 : FiniteLocalGL K (r+1) u),
      IsRegularElliptic g → KPMatrixOrbitalNonvanishing u (Φ u) g := by
    intro u hu hne
    obtain ⟨j,rfl⟩ := ((hT u).mp hu).resolve_left hne
    rw [heq]
    exact (hf j).2.2
  have hc₀ : BaseChange.HasVanishingConstantTerms ⇑(Φ (v j₀)) := by
    rw [heq]
    exact hcusp _ rfl
  obtain ⟨R,a,F,ha,hF,hQF,hFw,ht⟩ := kpRadialCutoffTrace K r n μC T Φ (v j₀) w
    (hj j₀) (Finset.mem_insert_self _ _) (hn j₀) hc₀ horb Q hQ
  obtain ⟨S,D,hD,hS,htr,hfix,hdist⟩ := kpGlobalTestPresentation K r T F (a 0) ht
  refine ⟨S,D,R,a,hD,ha,htr,hS,fun u hu => hfix u (mt (hT u).mp hu),?_,?_⟩
  · let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
    have : CharZero (w.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
    obtain ⟨ν,hν,hne⟩ := hdist w (Finset.mem_insert_self _ _)
    refine ⟨?_, F w, hQF, ν,hν,hne⟩
    exact discrete_of_elliptic_test (D.localComponent w).representation (hD w).2
      (cuspidalUnitaryLocalUnitarity K r S.val hS D w (hD w).1 (hD w).2)
      (D.exists_generic_at_completion hS w (hD w).1 (hD w).2) (F w)
      (fun x hx => hFw x (subset_tsupport _ hx)) ν hne
  intro j
  obtain ⟨ν,hν,hne⟩ := hdist (v j) (hj j)
  rw [hF _ (hn j),heq] at hne
  have hunit := cuspidalUnitaryLocalUnitarity K r S.val hS D (v j) (hD _).1 (hD _).2
  have hgen := D.exists_generic_at_completion hS (v j) (hD _).1 (hD _).2
  exact (hf j).2.1 _ (D.localComponent (v j)).representation (hD _).2 (hD _).1 hunit hgen ν hne

#check KPRadialCutoffGlobalizationStatement
end Langlands.TraceFormula
