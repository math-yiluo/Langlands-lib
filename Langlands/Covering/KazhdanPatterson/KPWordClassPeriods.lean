import Langlands.Covering.KazhdanPatterson.KPLinearWordKernel
import Langlands.Covering.KazhdanPatterson.KPCoverWordPeriod
import Langlands.Covering.KazhdanPatterson.KPRankTwoClassExhaustion
import Langlands.Covering.KazhdanPatterson.KPRankTwoCoverClassPeriod

/-! # Rational classes in the two labelled word traces -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

/-- Class contributions with a fixed finite index set and a complementary
spectral term. Both functions include the Haar conversions. -/
structure KPClassCutoff (D : Type*) where
  classes : Finset D
  term : ℝ → D → ℂ
  complement : ℝ → ℂ

/-- Subtract the complement at each cutoff before taking the limit. -/
def KPClassCutoff.value {D : Type*} (P : KPClassCutoff D) (i : ℝ) : ℂ :=
  (∑ x ∈ P.classes, P.term i x) - P.complement i

section Linear
open Filter Langlands.Global.GeneralLinearGroupPoints KPSphericalCuspidalFamily
open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (FinitePlace K)}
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
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
open scoped CompactlySupported _root_.Topology
open Langlands.QuotientIntegration JacquetLanglands ArchimedeanGL RankTwoMoments
variable (g : SmoothCompactKernel K (r+1))
  (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
  (l : List ({v // v ∉ V} × Fin (r+2) × Bool))
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "τ" => ordinaryPeriodMeasure K r
local notation "U" => kpTraceLinearUnitary K r
local notation "T" => kpTraceAmbientWord l ∘L kpLinearRestrictedAction V g f
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space N := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology Δ := kpTraceNormOneRational_discrete K (r+1)
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
private local instance : (δ).IsHaarMeasure := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
local notation "c" => kpTraceLinearSplitScale K r α 1
local notation "F" => ordinarySplitAverage α (Nat.succ_ne_zero r) (kpLinearWordKernel g f l)
private local instance : (δ).IsMulRightInvariant := (kpTraceLinearUnitary.haar (K := K) (r := r)).2
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "a" => (periodHaarFactor K α (Nat.succ_ne_zero r) : ℂ) * kpLinearNormalization K r

omit [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] in
theorem kpLinearWordKernel.finite_classes : (rationalClassSupport (R) F).Finite :=
  finite_rationalClassSupport (R) (N).subtype continuous_subtype_val (fun _ => rfl) F

variable [CompactSpace (AdeleQuotient K)]
    (u : KPLinearIndex K r → ℝ) (t : ℝ)
    (p : PeriodCells (LeftQuotient (adelicDeterminantNormOneRational K (r+1))))
    (B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (r+1))))
    [IsFiniteMeasure (ordinaryPeriodMeasure K r)]

/-- Ordinary class periods and the complementary diagonal on the norm-one quotient. -/
def kpLinearWordClassPeriods : KPClassCutoff (ConjClasses (RationalGL K (r+1))) where
  classes := (kpLinearWordKernel.finite_classes g f l α).toFinset
  term i x := (a) * rationalClassPeriod Δ R τ F (B i) x
  complement i := (a) * ∫ x in B i, p.diagonal («μ» := τ)
    (isometryConj U (((c) • (T)) ∘L (kpLinearLabelSpace u t)ᗮ.starProjection)) x ∂τ

/-- The ordinary class sum with the complementary diagonal removed has the
original labelled word trace as its limit. -/
theorem kpLinearRestrictedWordTrace.class_limit
    (hm : ∀ i, MeasurableSet (B i)) (hk : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => τ (B i)ᶜ) atTop (𝓝 0)) :
    Tendsto (kpLinearWordClassPeriods g f l α u t p B).value atTop
      (𝓝 (kpLinearRestrictedWordTrace V g f u t l)) := by
  have h := (kpLinearRestrictedWordTrace.period_limit g f l α u t p hm hk ho).const_mul
    (periodHaarFactor K α (Nat.succ_ne_zero r) : ℂ)
  rw [← mul_assoc, periodHaarFactor_mul_splitScale, one_mul] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [KPClassCutoff.value, kpLinearWordClassPeriods]
  rw [integral_eq_sum_rationalClassKernel kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range ordinaryPeriodMeasure_compatible F
    (kpLinearWordKernel.finite_classes g f l α) (hk i), ← mul_assoc, mul_sub, Finset.mul_sum]
  rfl

end Linear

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
variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
  (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (β : Measure (InfiniteAdelicGL K (r+1))) [β.IsHaarMeasure]
variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
variable (A : C.CoverPeriodModel hν μ) [IsFiniteMeasure A.volume]
  (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
local notation "P" => kpLabelSpace hν C.ε.val B δ t
local notation "ρ" => A.volume
local notation "U" => A.unitary.symm
local notation "L" => C.tameWordOperator V hv ϖ hν l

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

/-- The covering class periods on the ordinary quotient. The complementary
cell diagonal upstairs is integrated over the inverse image of each cutoff. -/
def coverWordClassPeriods :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v))
      (_hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    KPClassCutoff (ConjClasses (RationalGL K (r+1))) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm' u hu
  let T := L ∘L C.fullTraceTest hr h1 V S β ν hν m u g
  let w := C.coverSplitScale α «μ» /
    ((C.selectedCoverMass V hv hV S «η» m : ℂ) * C.traceProductScale hr h1 «η» β)
  let F := C.coverSplitKernel α (k u hu)
  exact {
    classes := coveringClasses C F
    term := fun i x => w⁻¹ * coveringClassPeriod C F (E i) x
    complement := fun i => w⁻¹ * ∫ x in C.periodProjection ⁻¹' E i, b.diagonal («μ» := ρ)
      (isometryConj U ((w • T) ∘L (P)ᗮ.starProjection)) x ∂ρ }

/-- On windows exhausting the ordinary quotient in measure, the normalized
covering class sum minus its complement tends to the labelled trace. -/
theorem traceTest_class_limit (hμ : C.ProjectionMeasure (δ₀) «μ»)
    (hne : ν ≠ 0) (hl : C.TraceCentralLabels ν hν B δ)
    (hm : ∀ i, MeasurableSet (E i)) (hk : ∀ i, IsCompact (E i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K r (E i)ᶜ) atTop (𝓝 0)) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    Tendsto (C.coverWordClassPeriods V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t b E m u hu).value
      atTop (𝓝 (operatorTrace (L ∘L C.traceTest hr h1 V S β ν hν B δ t m u g))) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm' u hu
  let w := C.coverSplitScale α «μ» /
    ((C.selectedCoverMass V hv hV S «η» m : ℂ) * C.traceProductScale hr h1 «η» β)
  let F := C.coverSplitKernel α (k u hu)
  have hw : w ≠ 0 := div_ne_zero (C.coverSplitScale_ne_zero α «μ»)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (C.selectedCoverMass_pos V hv hV S «η» m).ne')
      (Complex.ofReal_ne_zero.mpr (C.traceProductScale_pos hr h1 «η» β).ne'))
  have hπ := C.periodProjection_preserving hμ A.compatible
  have ho' : Tendsto (fun i => ρ (C.periodProjection ⁻¹' E i)ᶜ) atTop (𝓝 0) :=
    ho.congr' (Eventually.of_forall fun i => (hπ.measure_preimage (hm i).compl.nullMeasurableSet).symm)
  have h := (C.traceTest_period_limit V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t hne hl b
    (fun i => hπ.measurable (hm i)) (fun i => C.periodProjection_proper.isCompact_preimage (hk i))
    ho' m u hu).const_mul w⁻¹
  rw [inv_mul_cancel_left₀ hw] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [KPClassCutoff.value, coverWordClassPeriods]
  rw [← C.coveringPeriod_eq_preimage hμ A.compatible F (hm i), coveringPeriod_eq_sum C F (hk i),
    mul_sub, Finset.mul_sum]

end KPTraceCoverData
end Langlands.KazhdanPatterson
