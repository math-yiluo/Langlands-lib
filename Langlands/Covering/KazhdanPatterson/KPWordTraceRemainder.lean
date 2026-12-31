import Langlands.Covering.KazhdanPatterson.KPEllipticPeriodComparison
import Langlands.Covering.KazhdanPatterson.KPWordClassPeriods
import Langlands.Covering.KazhdanPatterson.KPMixedBlockIdentity
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Removing regular elliptic classes from labelled word trace differences -/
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

namespace KPClassCutoff
variable {K : Type} [Field K] {r : ℕ}
local notation "Classes" => ConjClasses (GeneralLinear r K)

/-- The regular elliptic part before subtraction of the complementary diagonal. -/
def elliptic (P : KPClassCutoff Classes) (i : ℝ) : ℂ :=
  ∑ d ∈ P.classes with IsKPEllipticClass d, P.term i d

/-- The other classes, including singular classes, minus the contribution
from the orthogonal complement of the labelled space. -/
def remainder (P : KPClassCutoff Classes) (i : ℝ) : ℂ :=
  (∑ d ∈ P.classes with ¬ IsKPEllipticClass d, P.term i d) - P.complement i

theorem value_eq (P : KPClassCutoff Classes) (i : ℝ) :
    P.value i = P.elliptic i + P.remainder i := by
  unfold value elliptic remainder
  rw [← add_sub_assoc, Finset.sum_filter_add_sum_filter_not]

theorem remainder_limit {P Q : KPClassCutoff Classes} {x y a : ℂ}
    (hP : Tendsto P.value atTop (𝓝 x)) (hQ : Tendsto Q.value atTop (𝓝 y))
    (he : ∀ᶠ i in atTop, a * P.elliptic i = Q.elliptic i) :
    Tendsto (fun i => Q.remainder i - a * P.remainder i) atTop (𝓝 (y - a * x)) := by
  refine (hQ.sub (hP.const_mul a)).congr' ?_
  filter_upwards [he] with i hi
  rw [value_eq, value_eq, mul_add, hi]
  abel
end KPClassCutoff

section Mixed
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n r : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    {V : Finset (FinitePlace K)}
local notation "Word" => List ({v // v ∉ V} × Fin (r+2) × Bool)
local notation "Classes" => ConjClasses (GeneralLinear (r+1) K)

/-- A limit expansion of the remainders by proper blocks and diffuse
contributions gives the mixed trace identity, word by word. -/
theorem KPMixedBlockIdentity.of_remainder_limit {a : ℂ} {L T : Word → ℂ}
    (P Q : Word → KPClassCutoff Classes)
    (ht : ∀ l, Tendsto (fun i => (Q l).remainder i - a * (P l).remainder i) atTop
      (𝓝 (T l - a * L l))) {w : {v // v ∉ V}} {H G J W : Word → ℂ}
    (hh : KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r H)
    (hg : KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r G)
    (hj : KPDiffuseWordExpansion V r w J) (hw : KPDiffuseWordExpansion V r w W)
    (he : ∀ l, Tendsto (fun i => (Q l).remainder i - a * (P l).remainder i) atTop
      (𝓝 (a * (H l + J l) - (G l + W l)))) : KPMixedBlockIdentity hζ c V r a L T := by
  refine ⟨w,H,G,J,W,hh,hg,hj,hw,fun l => ?_⟩
  have h := tendsto_nhds_unique (ht l) (he l)
  linear_combination h
end Mixed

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
open JacquetLanglands
attribute [local instance] BaseChange.leftQuotientMeasurableSpace
local notation "N" => AdelicGL.determinantNormOne K (r+1)
private local instance : T2Space N := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology Δ := kpTraceNormOneRational_discrete K (r+1)
private local instance : (δ₀).IsHaarMeasure := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
private local instance : (δ₀).IsMulRightInvariant := (kpTraceLinearUnitary.haar (K := K) (r := r)).2
local notation "R" => kpTraceNormOneEmbedding K (r+1)
variable [CompactSpace (AdeleQuotient K)] [IsFiniteMeasure (ordinaryPeriodMeasure K r)]
    (j : SmoothCompactKernel K (r+1))
    (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
    (d : KPLinearIndex K r → ℝ)
    (p : PeriodCells (LeftQuotient (adelicDeterminantNormOneRational K (r+1))))
local notation "F" => ordinarySplitAverage α (Nat.succ_ne_zero r) (kpLinearWordKernel j f l)
local notation "U" => fun u hu => C.coverSplitKernel α (k u hu)
local notation "P" => kpLinearWordClassPeriods j f l α d t p E
local notation "Q" => C.coverWordClassPeriods V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t b E
local notation "s₀" => (periodHaarFactor K α (Nat.succ_ne_zero r) : ℂ) * kpLinearNormalization K r

/-- The labelled covering word trace minus a multiple of the ordinary trace
is the limit of the difference of the two nonelliptic remainders whenever
the corresponding summed orbital identity holds. -/
theorem traceTest_remainder_limit (hμ : C.ProjectionMeasure (δ₀) «μ»)
    (hne : ν ≠ 0) (hl : C.TraceCentralLabels ν hν B δ)
    (hm : ∀ i, MeasurableSet (E i)) (hk : ∀ i, IsCompact (E i))
    (hex : ∀ J : Set (↥N), IsCompact J → ∀ᶠ i in atTop, ∀ y ∈ J, leftQuotientMap Δ y ∈ E i)
    (a : ℂ) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v))
      (hu : ∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z),
    let w := C.coverSplitScale α «μ» /
      ((C.selectedCoverMass V hv hV S «η» m : ℂ) * C.traceProductScale hr h1 «η» β)
    (∀ (x : RationalGL K (r+1)), IsRegularElliptic x → ∀ (hp : IsRegularSemisimple (x ^ n))
      (e : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) (δ₀)),
      (a * (s₀)) * kpRootOrbitalSum n F x e = w⁻¹ * orbitalIntegral (R x) e.orbital
        (powerOrbitExtension C x hp ((U) u hu))) →
    Tendsto (fun i => ((Q) m u hu).remainder i - a * (P).remainder i) atTop
      (𝓝 (operatorTrace (L ∘L C.traceTest hr h1 V S β ν hν B δ t m u g) -
        a * kpLinearRestrictedWordTrace V j f d t l)) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  intro m hm' u hu w ho
  have he : Tendsto (fun i => ordinaryPeriodMeasure K r (E i)ᶜ) atTop (𝓝 0) := by
    rw [← measure_empty («μ» := ordinaryPeriodMeasure K r)]
    refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop _
      (fun i => (hm i).compl) ?_
    intro z
    obtain ⟨y,rfl⟩ := Quotient.exists_rep z
    filter_upwards [hex {y} isCompact_singleton] with i hi
    exact iff_of_false (fun h => h (hi y rfl)) (Set.notMem_empty _)
  refine KPClassCutoff.remainder_limit (kpLinearRestrictedWordTrace.class_limit j f l α d t p E hm hk he)
    (C.traceTest_class_limit V hv ϖ l hr h1 g hV S «η» β hν α «μ» A B δ t b E hμ hne hl hm hk he m u hu) ?_
  have hU := coverSplitKernel.antiGenuine C α (k u hu)
    (selectedWordKernel.antiGenuine C V hv ϖ l hr h1 g hV S u hu)
  have hc := C.elliptic_period_comparison hex (ordinaryPeriodMeasure_compatible («F» := K) (r := r))
    hk hr h1 F ((U) u hu) hU (kpLinearWordKernel.finite_classes j f l α) (a * (s₀)) w⁻¹ ho
  filter_upwards [hc] with i hi
  unfold KPClassCutoff.elliptic
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hi
  exact (mul_assoc a (s₀) _).symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
