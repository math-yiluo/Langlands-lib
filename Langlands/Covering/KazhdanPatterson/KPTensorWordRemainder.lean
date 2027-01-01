import Langlands.Covering.KazhdanPatterson.KPSelectedSectionTensors
import Langlands.Covering.KazhdanPatterson.KPWordTraceRemainder

/-! # The nonelliptic remainder for matched tensors and arbitrary tame words -/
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
  (l : List ({v : FinitePlace K // v ∉ V} × Fin (r+2) × Bool))
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) (g : SmoothCompactKernel K (r+1))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
variable (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "k" => C.selectedWordKernel V hv ϖ l hr h1 g hV S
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
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "e₀" => adelicHomeomorph K (r+1)
local notation "s" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r) (fun z => Subtype.ext z.property)

omit [LocallyCompactSpace N] [SecondCountableTopology N] in
private theorem absorb_split_scale (J : N → ℂ) (u : C_c(Z, ℂ))
    {x : RationalGL K (r+1)} (hx : IsRegularElliptic (x ^ n))
    (h : KPSectionOrbitRelation C (Nat.succ_pos r) (δ₀) J
      (kpTraceNormalizedSplit s α 1 u) (kpSectionSplitScale n α) x hx) :
    KPSectionOrbitRelation C (Nat.succ_pos r) (δ₀) J (C.coverSplitKernel α u) 1 x hx := by
  have hs : kpSectionSplitScale n α = (n : ℂ)⁻¹ := by
    apply mul_left_cancel₀ (NeZero.ne (n : ℂ))
    rw [kpSectionSplitScale_cancel, mul_inv_cancel₀ (NeZero.ne (n : ℂ))]
  have ha (y : M) : kpSectionSplitScale n α * kpTraceNormalizedSplit s α 1 u y =
      C.coverSplitKernel α u y := by
    change _ = kpTraceNormalizedSplit s α n u y
    simp only [kpTraceNormalizedSplit, kpTraceSplitAverage, inv_one, one_mul, hs, integral_const_mul]
  have ho (a : M) (y : LeftQuotient (twistedCentralizer (MonoidHom.id _) a)) :
      kpSectionSplitScale n α * twistedOrbitFunction (MonoidHom.id _) a
        (kpTraceNormalizedSplit s α 1 u) y =
        twistedOrbitFunction (MonoidHom.id _) a (C.coverSplitKernel α u) y := by
    obtain ⟨z,rfl⟩ := Quotient.exists_rep y
    exact ha _
  intro b'
  rw [h b', one_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => ho _ _)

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
local notation "F" => ordinarySplitAverage α (Nat.succ_ne_zero r) (kpLinearWordKernel j f₀ l)
local notation "U" => fun u hu => C.coverSplitKernel α (k u hu)

include heK hϖ in
/-- The selected word kernels satisfy the orbit relation with scalar one
when the covering split average already includes division by the degree. -/
theorem SectionKernelPair.word_relation (hpair : C.SectionKernelPair hr h1 j g) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    ∀ (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    (∀ v, KPLinearOrbitalMatch (S v) (f v) (u v)) →
    ∀ x : RationalGL K (r+1), ∀ hx : IsRegularElliptic (x ^ n),
      KPSectionOrbitRelation C (Nat.succ_pos r) (δ₀) F ((U) u hu) 1 x hx := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  intro u hu hmatch x hx
  obtain ⟨a₀,b₀,h,ha,hb⟩ := SectionKernelPair.selected C hr h1 V j g e he heK hv hV S hpair f u hu hmatch
  have hlin := h.pair.linear_word_kernel C V l j f₀ ha
  have hcov := tameWordFactors.tensor C V hv ϖ l h.pair.2.2.2.2.1
  rw [hb] at hcov
  have hF : kpTraceNormalizedSplit (kpTraceNormSplit (Nat.succ_ne_zero r)).symm α 1
      (linearTensor (kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)) (kpTraceLinearInsert l a₀)) =
      ⇑(F) := by
    funext y
    change _ = ∫ t', kpLinearWordKernel j f₀ l ((e₀).symm (kpTraceNormSplit (Nat.succ_ne_zero r) (t',y))) ∂α
    rw [← hlin]
    simp only [kpTraceNormalizedSplit, kpTraceSplitAverage, inv_one, one_mul, Function.comp_apply,
      ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.symm_symm]
  have hrel := h.relation C V hv ϖ l (δ₀) α hr h1 hϖ hx
  unfold KPSectionTensorRelation at hrel
  rw [hF,hcov] at hrel
  exact absorb_split_scale C α F (k u hu) hx hrel

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
  («η» : Measure (kpFiniteAdelicCover C.datum)) [«η».IsHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (β : Measure (InfiniteAdelicGL K (r+1))) [β.IsHaarMeasure]
variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  («μ» : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [«μ».IsHaarMeasure]
variable (A : C.CoverPeriodModel hν «μ») [IsFiniteMeasure A.volume]
  (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
local notation "L" => C.tameWordOperator V hv ϖ hν l

variable [CompactSpace (AdeleQuotient K)] [IsFiniteMeasure (ordinaryPeriodMeasure K r)]
variable (d : KPLinearIndex K r → ℝ)
    (p : PeriodCells (LeftQuotient (adelicDeterminantNormOneRational K (r+1))))
local notation "P" => kpLinearWordClassPeriods j f₀ l α d t p E
local notation "Q" => C.coverWordClassPeriods V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t b E
local notation "s₀" => (periodHaarFactor K α (Nat.succ_ne_zero r) : ℂ) * kpLinearNormalization K r

/-- The ratio of Haar conversion factors in the word trace comparison,
including the multiplicity of the scalar roots of an elliptic power. -/
def tensorWordScale :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure], ℂ := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm
  let w := C.coverSplitScale α «μ» /
    ((C.selectedCoverMass V hv hV S «η» m : ℂ) * C.traceProductScale hr h1 «η» β)
  exact w⁻¹ / ((n : ℂ) * (s₀))

include heK hϖ in
/-- The difference of labelled traces for a matched pair is a limit involving
only the nonelliptic classes and the complementary diagonals. -/
theorem SectionKernelPair.remainder_limit (hpair : C.SectionKernelPair hr h1 j g)
    (hμ : C.ProjectionMeasure (δ₀) «μ»)
    (hne : ν ≠ 0) (hl : C.TraceCentralLabels ν hν B δ)
    (hm : ∀ i, MeasurableSet (E i)) (hk : ∀ i, IsCompact (E i))
    (hex : ∀ J : Set (↥N), IsCompact J → ∀ᶠ i in atTop, ∀ y ∈ J, leftQuotientMap Δ y ∈ E i) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    (∀ v, KPLinearOrbitalMatch (S v) (f v) (u v)) →
    let a := C.tensorWordScale V hv hr h1 hV S α «η» β «μ» m
    Tendsto (fun i => ((Q) m u hu).remainder i - a * (P).remainder i) atTop
      (𝓝 (operatorTrace (L ∘L C.traceTest hr h1 V S β ν hν B δ t m u g) -
        a * kpLinearRestrictedWordTrace V j f₀ d t l)) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm' u hu hmatch a
  refine C.traceTest_remainder_limit V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t b E j f₀ d p
    hμ hne hl hm hk hex a m u hu ?_
  intro x hx hp b'
  have ho := SectionKernelPair.word_relation C V hv ϖ l hr h1 g hV S α j hϖ e he heK f hpair u hu hmatch
  have hpow := (kpElliptic_power_iff (Nat.succ_pos r) hζ h1 x).mpr hx
  rw [kpRootOrbitalSum.of_section C hex (ordinaryPeriodMeasure_compatible («F» := K) (r := r))
    hk F ((U) u hu) 1 ho x hpow b', mul_one, ← mul_assoc]
  have hs : (s₀) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (periodHaarFactor_pos («F» := K) (α := α) (Nat.succ_ne_zero r)).ne'))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpLinearFactors_commonScale K r).choose_spec.1.ne'))
  rw [mul_assoc a, mul_comm (s₀)]
  dsimp only [a, tensorWordScale]
  rw [div_mul_cancel₀ _ (mul_ne_zero (NeZero.ne (n : ℂ)) hs)]

end KPTraceCoverData
end Langlands.KazhdanPatterson
