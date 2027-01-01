import Langlands.Covering.KazhdanPatterson.KPTensorWordScale
import Langlands.Covering.KazhdanPatterson.KPWordKernelMaps
import Langlands.Covering.KazhdanPatterson.KPLinearOrbitalWord

/-! # Normalized word comparison for section pairs -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open Filter Global
open scoped Classical _root_.Topology
open Filter Langlands.Global.GeneralLinearGroupPoints KPSphericalCuspidalFamily
open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

open GroupSchemeFunctions DiscreteHeckeIsolation
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.UnitaryOccurrence KPArchRadial
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace


/-- The ordinary infinite kernel in the normalization of the orbital word trace. -/
def kpPowerNormalizedKernel {K : Type} [Field K] [NumberField K] {r : ℕ} (n : ℕ)
    (j : SmoothCompactKernel K (r+1)) : SmoothCompactKernel K (r+1) :=
  (kpInfinitePowerScale K (r+1) n : ℂ) • j

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Z" => (D).cocycle.Extension
local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
open Filter Langlands.QuotientIntegration RankTwoMoments Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal _root_.Topology
local notation "M" => Z ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift
local notation "X" => LeftQuotient Γ
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj
  (Nat.succ_ne_zero r) (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D C.rationalLift
  hLift C.levels C.proj (Nat.succ_ne_zero r)
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
variable (V : Finset (FinitePlace K))
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) (g : SmoothCompactKernel K (r+1))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
variable (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    (b : PeriodCells (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift)))
    (E : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (r+1))))
open JacquetLanglands
attribute [local instance] BaseChange.leftQuotientMeasurableSpace
local notation "N" => AdelicGL.determinantNormOne K (r+1)
private local instance : T2Space N := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology Δ := kpTraceNormOneRational_discrete K (r+1)
private local instance : (δ₀).IsHaarMeasure := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
private local instance : (δ₀).IsMulRightInvariant := (kpTraceLinearUnitary.haar (K := K) (r := r)).2
variable (j : SmoothCompactKernel K (r+1))
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open kpTraceCentreCoordinates
variable [T2Space (AdelicGL K (r+1))] [LocallyCompactSpace (AdelicGL K (r+1))]
    [SecondCountableTopology (AdelicGL K (r+1))]
    (hϖ : ∀ w : {v : FinitePlace K // v ∉ V}, GeneralLinear.Iwasawa.IsUniformizingElement
      (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w))
    (e : ∀ v : FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion))
local notation "f₀" => kpLinearCompletionTests e he V f
variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
  («η» : Measure (kpFiniteAdelicCover C.datum)) [«η».IsHaarMeasure]
variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  («μ» : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [«μ».IsHaarMeasure]
variable (A : C.CoverPeriodModel hν «μ») [IsFiniteMeasure A.volume]
  (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
variable [CompactSpace (AdeleQuotient K)] [IsFiniteMeasure (ordinaryPeriodMeasure K r)]
variable (d : KPLinearIndex K r → ℝ)
    (p : PeriodCells (LeftQuotient (adelicDeterminantNormOneRational K (r+1))))

local notation "Word" => List ({v : FinitePlace K // v ∉ V} × Fin (r+2) × Bool)
local notation "β" => ArchimedeanGL.leftHaarMeasure K (r+1)
private local instance : MeasurableSpace (InfiniteAdelicGL K (r+1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace (InfiniteAdelicGL K (r+1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
private local instance (v : FinitePlace K) : MeasurableSpace
    (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : FinitePlace K) : BorelSpace
    (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩

omit [T2Space (AdelicGL K (r+1))] [LocallyCompactSpace (AdelicGL K (r+1))]
    [SecondCountableTopology (AdelicGL K (r+1))] [IsFiniteMeasure (ordinaryPeriodMeasure K r)] in
include heK in
/-- The factor on the ordinary trace can be transferred to the infinite
kernel and the prescribed orbital coefficient, even for empty spectrum. -/
theorem tensorWordScale_mul_trace (hμ : C.ProjectionMeasure (δ₀) «μ») :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (a : V → ℝ≥0),
    (∀ v, (m v).map (projection ((τ) v)) = a v • kpLinearCompletionHaar e he r v.val) →
    ∀ l : Word, C.tensorWordScale V hv hr h1 hV S α «η» β «μ» m *
      kpLinearRestrictedWordTrace V j f₀ d t l = kpOrbitalWordScale V n a r *
        kpLinearRestrictedWordTrace V (kpPowerNormalizedKernel n j) f₀ d t l := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  intro m hm a ha l
  rcases isEmpty_or_nonempty (KPLinearIndex K r) with h | hi
  · simp [kpLinearRestrictedWordTrace, kpTraceLinearWordTrace]
  obtain ⟨i⟩ := hi
  have hs : (kpInfinitePowerScale K (r+1) n : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold kpInfinitePowerScale
    exact pow_ne_zero _ (Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)).ne'
  have ht : kpLinearRestrictedWordTrace V (kpPowerNormalizedKernel n j) f₀ d t l =
      (kpInfinitePowerScale K (r+1) n : ℂ) * kpLinearRestrictedWordTrace V j f₀ d t l :=
    congrFun (map_smul (kpLinearWordMap V f₀ d t) (kpInfinitePowerScale K (r+1) n : ℂ) j) l
  rw [C.tensorWordScale_eq_prod hr h1 «η» α «μ» V hv hV S e he heK hμ i m a ha,
    ht, kpOrbitalWordScale, ← mul_assoc, div_mul_cancel₀ _ hs]

local notation "P" => fun l => kpLinearWordClassPeriods j f₀ l α d t p E
local notation "Q" => fun l => C.coverWordClassPeriods V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t b E

include heK hϖ in
/-- A spectral limit formula for the nonelliptic and complementary terms
suffices for mixed comparison with the orbital coefficient. -/
theorem SectionKernelPair.mixed_of_limit (hpair : C.SectionKernelPair hr h1 j g)
    (hμ : C.ProjectionMeasure (δ₀) «μ»)
    (hne : ν ≠ 0) (hl : C.TraceCentralLabels ν hν B δ)
    (hm : ∀ i, MeasurableSet (E i)) (hk : ∀ i, IsCompact (E i))
    (hex : ∀ J : Set (↥N), IsCompact J → ∀ᶠ i in atTop, ∀ y ∈ J, leftQuotientMap Δ y ∈ E i) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z)
      (a : V → ℝ≥0),
    (∀ v, (m v).map (projection ((τ) v)) = a v • kpLinearCompletionHaar e he r v.val ∧
      KPLinearOrbitalMatch (S v) (f v) (u v)) →
    let z := C.tensorWordScale V hv hr h1 hV S α «η» β «μ» m
    let q := kpOrbitalWordScale V n a r
    ∀ (w : {v // v ∉ V}) (H R J W : Word → ℂ),
    KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r H →
    KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r R →
    KPDiffuseWordExpansion V r w J → KPDiffuseWordExpansion V r w W →
    (∀ l : Word, Tendsto (fun i => ((Q) l m u hu).remainder i - z * ((P) l).remainder i) atTop
      (𝓝 (q * (H l + J l) - (R l + W l)))) →
    KPMixedBlockIdentity hζ c V r q
      (kpLinearRestrictedWordTrace V (kpPowerNormalizedKernel n j) f₀ d t)
      (fun l => operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L
        C.traceTest hr h1 V S β ν hν B δ t m u g)) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm' u hu a ha z q w H R J W hh hg hj hw hlim
  refine ⟨w,H,R,J,W,hh,hg,hj,hw,fun l => ?_⟩
  have ht := SectionKernelPair.remainder_limit C V hv ϖ l hr h1 g hV S α b E j hϖ e he heK f
    «η» β hν «μ» A B δ t d p hpair hμ hne hl hm hk hex m u hu (fun v => (ha v).2)
  have h := tendsto_nhds_unique ht (hlim l)
  rw [C.tensorWordScale_mul_trace V hv hr h1 hV S α j e he heK f «η» «μ» t d hμ m a
    (fun v => (ha v).1) l] at h
  linear_combination h

end KPTraceCoverData
end Langlands.KazhdanPatterson
