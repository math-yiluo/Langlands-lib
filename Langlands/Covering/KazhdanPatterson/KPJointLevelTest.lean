import Langlands.Covering.KazhdanPatterson.KPJointCoverAverage
import Langlands.Covering.KazhdanPatterson.KPSectionCoverFiber

/-! # Compact convolution realizing the finite level average -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory MeasureTheory.Measure Global HarmonicAnalysis KTheory KPArchRadial
open BaseChange JacquetLanglands TraceFormula Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)

local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space E := (cov).t2Space
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ) [IsFiniteMeasure δ]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ
open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance : LocallyOfFiniteType (kpLinearScheme K 2).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
  inferInstance
private local instance : MeasurableSpace E := borel _
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : LocallyCompactSpace E := (cov).locallyCompactSpace
private local instance : SecondCountableTopology E := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

open Langlands.Analysis
local notation "A" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D
local notation "q" => coverAssembly D C.levels C.proj
local notation "η" => coverHaarMeasure cov
private local instance : SecondCountableTopology A := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : SecondCountableTopology B := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace A :=
  (isFiniteCentralCover_kpPureArchimedeanProjection D C.levels C.proj).locallyCompactSpace
private local instance : LocallyCompactSpace B := (finiteProjection_cover D C.levels C.proj).locallyCompactSpace

variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)]
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (β : Measure (kpPureArchimedeanSubgroup C.datum)) [β.IsHaarMeasure]
    (ν : Measure (kpFiniteAdelicCover C.datum)) [ν.IsHaarMeasure]
open scoped CompactlySupported
open Langlands.Hecke
open private quotient_norm quotient_continuous from Langlands.Covering.KazhdanPatterson.KPJointCoverOperator
private local instance : Fintype (q).hom.ker :=
  letI := coverAssembly_finite_ker D C.levels C.proj
  Fintype.ofFinite _

variable (L : OpenSubgroup (kpFiniteAdelicCover C.datum))
    (hL : IsCompact (L : Set (kpFiniteAdelicCover C.datum)))
    (φ : C_c(kpPureArchimedeanSubgroup C.datum, ℂ))
local notation "b" => HeckeAlgebra.normalizedIndicator ν L hL
local notation "b₀" => HeckeAlgebra.toTestFunction ν b
local notation "k" => (q).fiberSum φ b
local notation "a₀" => C.jointCoverScale α μ β ν * (Fintype.card (q).hom.ker : ℂ)

/-- Assemble the archimedean kernel and the normalized finite indicator,
then descend along the split centre, cancelling the measure and multiplicity factors. -/
def jointLevelTest : C_c(M, ℂ) :=
  let h := kpTraceNormalizedSplit_test d α (n : ℂ)
    ((q).fiberSum_continuous (f := ⇑φ) (g := ⇑(b₀)) φ.continuous (b₀).continuous)
    ((q).fiberSum_compact φ.hasCompactSupport (b₀).hasCompactSupport)
  (a₀)⁻¹ • (⟨⟨kpTraceNormalizedSplit d α n k,h.1⟩,h.2⟩ : C_c(M, ℂ))

/-- The convolution acts on the whole quotient by the integrated archimedean
kernel followed by normalized integration over the finite level. -/
theorem jointLevelTest_integral (hφ : Integrable φ β) (x : H) :
    (∫ y, C.jointLevelTest α μ β ν L hL φ y • R y x ∂μ) =
    (C.finiteCoverAction hδ ν b ((b₀).integrable ν) * C.genuineArchKernel hδ β φ hφ) x := by
  have hk : Continuous k := (q).fiberSum_continuous φ.continuous (b₀).continuous
  have hK : HasCompactSupport k := (q).fiberSum_compact φ.hasCompactSupport (b₀).hasCompactSupport
  have hp := (q).fiberSum_integral β ν η (kpL2BoundedAction hδ)
    (fun g v => (kpL2RightTranslate δ hδ g).norm_map v)
    (fun v => continuous_kpL2RightAction_orbit hδ hσ C.levels C.proj hr (fun z => Subtype.ext z.property) v)
    φ b φ.continuous (b₀).continuous hφ ((b₀).integrable ν) x
  simp only [coverAssembly_arch, coverAssembly_finite] at hp
  have hne : a₀ ≠ 0 := mul_ne_zero (C.jointCoverScale_ne_zero α μ β ν)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  change (∫ y, ((a₀)⁻¹ * kpTraceNormalizedSplit d α n k y) • R y x ∂μ) = _
  simp_rw [mul_smul]
  rw [integral_smul,inv_smul_eq_iff₀ hne,
    ← kpTraceSplitOperator.apply d α n μ R (quotient_norm C hδ) (quotient_continuous C hδ) hk hK x,
    kpTraceSplitOperator.full d α n μ R (quotient_norm C hδ) (quotient_continuous C hδ) η hk hK x,
    mul_smul]
  refine Eq.trans ?_ (congrArg (fun z => C.jointCoverScale α μ β ν • z) hp)
  dsimp only [jointCoverScale, ProductAssembly.splitScale]
  rw [smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ((q).scale_pos β ν η).ne'),
    NNReal.smul_def,mul_smul,Complex.coe_smul]
  simp only [kpTraceCoverSplit_apply]
  rfl

end Langlands.KazhdanPatterson.KPTraceCoverData
