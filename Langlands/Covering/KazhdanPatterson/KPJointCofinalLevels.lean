import Langlands.Covering.KazhdanPatterson.KPJointLevelSmooth
import Langlands.Covering.KazhdanPatterson.KPJointCoverInitial
import Langlands.Representation.Unitary.IntegratedConvolutionProof

/-! # Smoothing estimates on a cofinal family of finite levels -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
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
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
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
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
local notation "H" => Lp ℂ 2 δ
open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open NormalizedTwoCocycle.Extension (inl)
open scoped _root_.InnerProductSpace _root_.Topology
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
variable [IsFiniteMeasure δ]
open Langlands.Covering.CentralCover
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
private local instance : T2Space E := (cov).t2Space
open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance : LocallyOfFiniteType (kpLinearScheme K 2).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
  inferInstance
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : LocallyCompactSpace E := (cov).locallyCompactSpace
private local instance : SecondCountableTopology E := (cov).secondCountableTopology
variable
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (ν : Measure (kpFiniteAdelicCover C.datum)) [ν.IsHaarMeasure]
open KPArchRadial
open scoped Classical
open Langlands.Hecke Langlands.Covering.GenuineAutomorphic BaseChange
local notation "Hf" => kpFiniteAdelicCover D
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
private local instance : SecondCountableTopology Hf := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace Hf := (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
variable (L : OpenSubgroup (kpFiniteAdelicCover C.datum))
    (hL : IsCompact (L : Set (kpFiniteAdelicCover C.datum)))
    (U : OpenSubgroup (kpFiniteAdelicCover C.datum))
    (hU : IsCompact (U : Set (kpFiniteAdelicCover C.datum)))
local notation "b" => HeckeAlgebra.normalizedIndicator ν L hL
local notation "c" => HeckeAlgebra.normalizedIndicator ν U hU

/-- Normalized finite averaging on the entire automorphic Hilbert space. -/
def finiteLevelOperator : H →L[ℂ] H :=
  C.finiteCoverAction hδ ν b ((HeckeAlgebra.toTestFunction ν b).integrable ν)

theorem finiteLevelOperator_mul_of_le (hUL : U ≤ L) :
    C.finiteLevelOperator hδ ν L hL * C.finiteLevelOperator hδ ν U hU = C.finiteLevelOperator hδ ν L hL := by
  obtain ⟨hi,he⟩ := integratedActionConvolution Hf H ν ((kpL2BoundedAction hδ).comp (Hf).subtype)
    (fun y x => (kpL2RightTranslate δ hδ y.val).norm_map x)
    (fun x => ((continuous_kpL2RightAction_orbit hδ hσ C.levels C.proj hr
      (fun z => Subtype.ext z.property) x).comp continuous_subtype_val).aestronglyMeasurable)
    b c ((HeckeAlgebra.toTestFunction ν b).integrable ν) ((HeckeAlgebra.toTestFunction ν c).integrable ν)
  refine he.symm.trans ?_
  ext1 x
  change (∫ y : Hf, (b * c) y • kpL2BoundedAction hδ y.val x ∂ν) =
    ∫ y : Hf, b y • kpL2BoundedAction hδ y.val x ∂ν
  rw [HeckeAlgebra.normalizedIndicator_mul_of_ge ν L hL U hU hUL]
private local instance : CompleteSpace (C.jointCoverBase hδ) := (C.jointCoverBase_closed hδ).completeSpace_coe

/-- A Hilbert–Schmidt bound for a smaller subgroup suffices at the given level. -/
theorem jointLevelAverage_of_le (hUL : U ≤ L) (T : H →L[ℂ] H)
    (ht : IsHilbertSchmidt (C.jointLevelAverage hδ ν U hU T)) :
    IsHilbertSchmidt (C.jointLevelAverage hδ ν L hL T) := by
  have he : C.finiteLevelOperator hδ ν L hL * C.jointLevelAverage hδ ν U hU T =
      C.jointLevelAverage hδ ν L hL T := by
    unfold jointLevelAverage jointCoverDiscrete
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (fun R => R * T * (C.jointCoverBase hδ).starProjection)
      (C.finiteLevelOperator_mul_of_le hδ ν L hL U hU hUL)
  rw [← he]
  exact isHilbertSchmidt_postcomp _ _ ht

namespace CoverPeriodModel
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable (τ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [τ.IsHaarMeasure]
variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)]
    (β : Measure (kpPureArchimedeanSubgroup C.datum)) [β.IsHaarMeasure]
open Langlands.Global.ArchimedeanGL Langlands.Archimedean
open scoped Manifold ContDiff Matrix.Norms.Operator
attribute [local instance] jointArchChart
local notation "Z" => kpPureArchimedeanSubgroup D
local notation "I" => 𝓘(ℝ, ArchimedeanMatrix K 2)
variable {C hδ τ} (A : C.CoverPeriodModel hδ τ)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (1+1))))
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- For each smooth test, allow both a refinement of the finite level and a
choice of the exceptional places adapted to this refinement. -/
def HasCofinalSquares : Prop :=
  ∀ (L : OpenSubgroup Hf), IsCompact (L : Set Hf) → ∀ φ : C_c(Z, ℂ), ContMDiff I 𝓘(ℝ, ℂ) ∞ φ →
    ∃ (U : OpenSubgroup Hf) (hU : IsCompact (U : Set Hf)), U ≤ L ∧
    ∃ (V : Finset (FinitePlace K)) (hv : ∀ w : {v // v ∉ V},
      (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
      A.HasSquareBound hv B (C.jointLevelGenuine τ β ν U hU φ α)

private local instance : T2Space N := (normOneAdelicHomeomorph K (1+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology Δ := kpTraceNormOneRational_discrete K (1+1)

variable {A B α β ν}
theorem HasCofinalSquares.smoothLevelBounds (h : A.HasCofinalSquares ν β α B)
    (hτ : C.ProjectionMeasure (δ₀) τ) (hb : ∀ r, IsCompact (B r))
    (he : ∀ x, ∀ᶠ r in atTop, x ∈ B r) : C.HasSmoothLevelBounds hδ ν β := by
  let : T1Space (N) := T2Space.t1Space
  let := leftQuotient_t2Space Δ Subgroup.isClosed_of_discreteTopology
  have hm : ∀ r, MeasurableSet (B r) := fun r => (hb r).measurableSet
  have := finite_ordinaryPeriodMeasure K
  intro L hL φ hφ hi
  obtain ⟨U,hU,hUL,V,hv,hs⟩ := h L hL φ hφ
  apply C.jointLevelAverage_of_le hδ ν L hL U hU hUL
  exact HasSquareBound.levelAverage β ν U hU φ α hs hτ hm hb (cutoff_compl_tendsto _ hm he) hi

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
