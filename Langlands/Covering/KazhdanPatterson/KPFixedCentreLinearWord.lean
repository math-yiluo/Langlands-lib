import Langlands.Covering.KazhdanPatterson.KPFixedCentreTranslateWord
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchedWord
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCut

/-! # Linear word traces with full central factors -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula
open private periodic_right from Langlands.Covering.KazhdanPatterson.KPTraceCentralRange
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Transfer the trace to a different compact representative of the same
full central average, keeping the central character and measure. -/
theorem kpTraceOperatorTrace.of_full_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ]
    {dg : Measure G} [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    {s t : KPTraceCentralTest Γ} [s.μ.IsHaarMeasure] {z : ℂ}
    (h : kpTraceOperatorTrace Γ dg s.cut z) (hω : s.ω = t.ω) (hm : s.μ = t.μ)
    (he : s.full = t.full) : kpTraceOperatorTrace Γ dg t.cut z := by
  obtain ⟨ν,hν,T,hT,ht,hz⟩ := h
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := hν.regular
  let ρ := quotientRightRegular Γ ν hν.right_invariant
  let R : Representation ℂ G (Lp ℂ 2 ν) :=
    { toFun g := (ρ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g k; rw [map_mul]; rfl }
  have hb (g : G) : Continuous (R g) := (ρ g).continuous
  exact ⟨ν,hν,T,fun x => (hT x).trans (s.integral_cut_eq_of_full_eq R hb
    (continuous_quotientRightRegular_apply Γ ν hν.right_invariant)
    (periodic_right ν hν.right_invariant) dg t hω hm he x), ht,hz⟩

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "G" v:max => FiniteLocalGL K (r + 1) v
local notation "μ" v:max => sphericalHaar (padicField v) r

private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)
private local instance (v : FinitePlace K) : T2Space (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r + 1)
private local instance (v : FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace (r + 1)
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "X" => fun w : Letter => G w.1.val
local notation "i" => fun w : Letter => (Sum.inl w.1.val : KTheory.NumberFieldPlace K)
local notation "ν" => fun w : Letter => μ w.1.val
local notation "R" => kpTraceLinearAction K r
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "P" => kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)
local notation "p" => fun w : Letter => kpTraceLinearCoordinate (r := r) w.1.val
open scoped CompactlySupported
open KPTraceCoverData
open private linear_open from Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearProduct

variable [T2Space (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]

/-- Hecke moments with one weight for each cuspidal class on the outside
level. The compact representatives are supported inside their full averages. -/
def HasKPLinearWordTraces [CompactSpace (AdeleQuotient K)] [DiscreteTopology Δ] (dg : Measure N) [dg.IsHaarMeasure]
    [dg.IsMulRightInvariant] (f : ∀ w, (L) w → ℂ) (a : kpTraceLinearIndex r V → ℂ) : Prop :=
  ∀ l : List Letter, ∃ (s : KPTraceCentralTest Δ) (z : ℂ),
    IsLinearProduct s.full (kpTraceLinearInsert l f) ∧ Function.support s.f ⊆ Function.support s.full ∧
    kpTraceOperatorTrace Δ dg s.cut z ∧
    HasSum (fun k : kpTraceLinearIndex r V => a k *
      (l.map (heckeLetters (kpLinearParameters r V k.val))).prod) z

variable {t : KPTraceCentralTest (adelicDeterminantNormOneRational K (r+1))}
  {f : ∀ w, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}

/-- The translated compact test realizes insertion on the full factors and
left composition by the ordered word on the canonical automorphic space. -/
theorem exists_kpLinearWordTest (ht : HasKPTestProduct P t.full f) (l : List Letter) :
    ∃ s : KPTraceCentralTest Δ, t.ω = s.ω ∧ t.μ = s.μ ∧
      HasKPTestProduct P s.full (kpTraceLinearInsert l f) ∧
      ∀ x : H, (∫ g, s.cut g • R g x ∂δ) = kpTraceAmbientWord l (∫ g, t.cut g • R g x ∂δ) := by
  have := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
  let j : ∀ w : Letter, C((X) w,N) := fun w =>
    ⟨fun g => ((d) ((e) (kpLinearPlaceMap K r w.1.val g))).2,
      ((d).continuous.comp (kpTraceLinearCoordinate.continuous w.1.val)).snd⟩
  let b : ∀ w : Letter, C_c((X) w,ℂ) := fun w =>
    ⟨⟨kpTraceLinearLetter w,(kpTraceLinearLetter w).continuous⟩,(kpTraceLinearLetter w).hasCompactSupport⟩
  have hj (w : Letter) (x : (X) w) : j w x = P (RestrictedProduct.mulSingle J ((i) w) ((p) w x)) := by
    change _ = ((d) (Q (RestrictedProduct.mulSingle J (.inl w.1.val) (kpTraceLinearCoordinate w.1.val x)))).2
    rw [kpTraceLinearCoordinate.single]
    rfl
  have hop (w : Letter) (x : H) : kpTraceAmbientLetter w x =
      ∫ g, b w g • kpTraceLinearBoundedAction K r (j w g) x ∂μ w.1.val := by
    rw [kpTraceAmbientLetter.apply]
    apply integral_congr_ae
    filter_upwards with g
    change _ = kpTraceLinearLetter w g • R (((d) ((e) (kpLinearPlaceMap K r w.1.val g))).2) x
    rw [kpTraceLinearAction.split,ContinuousMulEquiv.symm_apply_apply]
    rfl
  have he := t.translateWord_centre ν j b l
  refine ⟨t.translateWord ν j b l,he.1,he.2,?_,?_⟩
  · exact HasKPTestProduct.translateWord («X» := X) («G» := L) («p» := P) («K» := J) (f := f)
      t ν j b i p hj ht l
  intro x
  exact t.translateWord_action ν j b δ (kpTraceLinearBoundedAction K r)
    kpTraceLinearAction.continuous kpTraceAmbientLetter hop l x

variable [CompactSpace (AdeleQuotient K)]
  [DiscreteTopology (adelicDeterminantNormOneRational K (r+1))]

/-- The weights of one trace class operator with cuspidal image and spherical
range outside the exceptional set give the trace of every inserted word. -/
theorem kpTraceLinearOperator.wordTraces [t.μ.IsHaarMeasure]
    (hf : IsKPRestrictedTest J (kpTraceLinearRestriction (Nat.succ_ne_zero r) t.ω) f)
    (ht : IsLinearProduct t.full f) {T : H →L[ℂ] H} (hT : kpTraceLinearOperator t.cut T)
    (hfix : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r,
      canonicalL2LocalAction K r v g (T x) = T x) :
    letI := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
    letI := (kpTraceLinearUnitary.haar (K := K) (r := r)).2
    HasKPLinearWordTraces (V := V) δ f (fun k => kpLinearTraceWeight T (fun _ => 0) 0 k.val) := by
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  intro l
  have hq := ht.quotient (Nat.succ_ne_zero r) t.continuous_char hf
  obtain ⟨s,hsω,hsμ,hsp,hsa⟩ := exists_kpLinearWordTest hq l
  have hs : s.μ.IsHaarMeasure := hsμ ▸ (inferInstance : t.μ.IsHaarMeasure)
  have hF := restricted_linearInsert hf l
  obtain ⟨u,huμ,huω,hup,hu⟩ := exists_kpTraceLinearProduct (Nat.succ_ne_zero r) t.ω
    t.continuous_char t.trivial hF t.μ
  have hfull : s.full = u.full := hsp.unique (linear_open (Nat.succ_ne_zero r)).surjective
    (hup.quotient (Nat.succ_ne_zero r) t.continuous_char hF)
  obtain ⟨he,htc,hc⟩ := hT
  have hC := isTraceClass_sandwich T (Cusp).orthogonalProjectionOnto (Cusp).subtypeL htc
  refine ⟨u,_,hup,hu,?_,(kpTraceLinearWord_hasSum T (fun _ => 0) 0 hfix hC l).2⟩
  rw [kpTraceLinearWordTrace.eq_of_cuspidal l T htc hc 0]
  refine kpTraceOperatorTrace.of_full_eq ?_ (hsω.symm.trans huω.symm) (hsμ.symm.trans huμ.symm) hfull
  refine kpTraceLinearUnitary.trace (fun x => ?_) (isTraceClass_postcomp T _ htc)
  rw [ContinuousLinearMap.comp_apply, he, hsa]

end Langlands.KazhdanPatterson
