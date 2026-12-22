import Langlands.Covering.KazhdanPatterson.KPJointCoverLines
import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarPeriods

/-! # Continuous lines for the initial covering kernel -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Filter
open scoped _root_.Topology ENNReal Classical

/-- No monotonicity is needed for the cutoff tail if each point is eventually
in the cutoff and the quotient has finite volume. -/
theorem cutoff_compl_tendsto {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {B : ℝ → Set X} (hm : ∀ r, MeasurableSet (B r)) (he : ∀ x, ∀ᶠ r in atTop, x ∈ B r) :
    Tendsto (fun r => μ (B r)ᶜ) atTop (𝓝 0) := by
  let F := fun r => (B r)ᶜ.indicator (fun _ => (1 : ℝ≥0∞))
  have hf (r : ℝ) : Measurable (F r) := measurable_const.indicator (hm r).compl
  have hb (r : ℝ) : ∀ᵐ x ∂μ, F r x ≤ 1 := by
    filter_upwards with x
    simp only [F, Set.indicator_apply]
    split <;> simp
  have hl : ∀ᵐ x ∂μ, Tendsto (fun r => F r x) atTop (𝓝 0) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with r hx
    simp [F, hx]
  have hi := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := F) (f := fun _ => 0) (fun _ => 1) (Eventually.of_forall hf)
    (Eventually.of_forall hb) (by simp) hl
  simpa only [F, lintegral_indicator (hm _).compl, setLIntegral_one, lintegral_zero] using hi

end Langlands.KazhdanPatterson.RankTwoMoments

open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (1+1) 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (1+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ

open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open NormalizedTwoCocycle.Extension (inl)
open scoped _root_.InnerProductSpace _root_.Topology
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable {C hδ} {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
namespace CoverPeriodModel
variable (A : C.CoverPeriodModel hδ β)
variable [IsFiniteMeasure δ] {V : Finset (FinitePlace K)}
    {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n}
local notation "Words" => List ({v // v ∉ V} × ℕ × ℤ)

/-- A countable continuous-line expansion for convolution against a single
kernel, with the three outside actions and truncation formula. -/
def HasInitialLines (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (B : ℝ → Set Y) (k : M → ℂ) : Prop :=
  ∃ J : H →L[ℂ] H, (∀ v, J v = ∫ g, k g • R g v ∂β) ∧
  ∃ (I : Type) (_ : MeasurableSpace I) (_ : MeasurableSingletonClass I) (_ : Countable I),
    Nonempty (A.ContinuousLineData (I := I) hv J B)

variable {A} {B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (1+1)))}
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

private local instance : T2Space N := (normOneAdelicHomeomorph K (1+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology Δ := kpTraceNormOneRational_discrete K (1+1)

/-- The initial expansion suffices for the entire presented family. -/
theorem HasInitialLines.spectralAsymptotic {k : Words → M → ℂ} {z : ℂ} {t : Words → ℂ}
    (h : A.HasInitialLines hv B (k [])) (hβ : C.ProjectionMeasure (δ₀) β)
    (hb : ∀ r, IsCompact (B r)) (he : ∀ x, ∀ᶠ r in atTop, x ∈ B r)
    (hp : C.JointCoverPresentation hδ V hv β k z t)
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (k [])) :
    SpectralAsymptotic V t (fun r l => (jointMomentScale V l * z) * C.coveringPeriod (k l) (B r)) := by
  obtain ⟨J,hJ,I,_,_,_,⟨hL⟩⟩ := h
  let : T1Space (N) := T2Space.t1Space
  let := leftQuotient_t2Space Δ Subgroup.isClosed_of_discreteTopology
  have hm : ∀ r, MeasurableSet (B r) := fun r => (hb r).measurableSet
  have := finite_ordinaryPeriodMeasure K
  exact hL.spectralAsymptotic hβ hm hb (cutoff_compl_tendsto _ hm he) hp hf hJ

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
