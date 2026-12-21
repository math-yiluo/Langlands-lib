import Langlands.Covering.KazhdanPatterson.KPJointLevelTest
import Langlands.Covering.KazhdanPatterson.KPJointCoverSquare

/-! # Anti-genuine averaging of continuous level tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure BaseChange JacquetLanglands TraceFormula
open scoped CompactlySupported
section Average
variable {A G : Type*} [CommGroup A] [Fintype A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (j : A →* G) (ε : FaithfulCoefficientCharacter A)
    (g : C_c(G, ℂ))

private def coefficientTranslate (a : A) : C_c(G, ℂ) :=
  ⟨⟨fun x => g (j a * x), g.continuous.comp (continuous_const.mul continuous_id)⟩,
    g.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (j a))⟩

/-- Finite character projection for the left coefficient action on tests. -/
def kpTraceCoefficientAverage : C_c(G, ℂ) :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (ε.val a : ℂ) • coefficientTranslate j g a

theorem kpTraceCoefficientAverage_apply (x : G) :
    kpTraceCoefficientAverage j ε g x =
      (Fintype.card A : ℂ)⁻¹ * ∑ a : A, (ε.val a : ℂ) * g (j a * x) := by
  simp only [kpTraceCoefficientAverage, CompactlySupportedContinuousMap.smul_apply,
    CompactlySupportedContinuousMap.sum_apply, smul_eq_mul]
  rfl

theorem kpTraceCoefficientAverage_anti : kpTraceAntiGenuine j ε (kpTraceCoefficientAverage j ε g) := by
  intro b x
  rw [kpTraceCoefficientAverage_apply, kpTraceCoefficientAverage_apply, mul_left_comm
    (↑((ε.val b)⁻¹) : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro a
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, mul_assoc]
  rw [mul_left_comm (↑((ε.val b)⁻¹) : ℂ), ← mul_assoc (↑((ε.val b)⁻¹) : ℂ),
    Units.inv_mul, one_mul]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Pairing against a genuine orbit cancels the character weights term by term. -/
theorem kpTraceCoefficientAverage_integral (v : G → V) (hc : Continuous v)
    (hv : ∀ a x, v (j a * x) = (ε.val a : ℂ) • v x) :
    (∫ x, kpTraceCoefficientAverage j ε g x • v x ∂μ) = ∫ x, g x • v x ∂μ := by
  let w := fun x => g x • v x
  have hi (a : A) : Integrable (fun x => w (j a * x)) μ :=
    ((g.continuous.smul hc).comp (Homeomorph.mulLeft (j a)).continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.smul_right.comp_homeomorph (Homeomorph.mulLeft (j a)))
  have he (x) : kpTraceCoefficientAverage j ε g x • v x =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, w (j a * x) := by
    rw [kpTraceCoefficientAverage_apply, mul_smul, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp only [w, hv, mul_comm (↑(ε.val a) : ℂ), mul_smul]
  simp only [he]
  rw [integral_smul, integral_finsetSum _ (fun a _ => hi a)]
  simp only [integral_mul_left_eq_self w, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (show (Fintype.card A : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  rfl
end Average
end Langlands.KazhdanPatterson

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
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ) [IsFiniteMeasure δ]
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ
open scoped CompactlySupported
open Langlands.Analysis
open NormalizedTwoCocycle.Extension (inl)
open private quotient_norm quotient_continuous from Langlands.Covering.KazhdanPatterson.KPJointCoverOperator
local notation "j" => (QuotientGroup.mk' (kpSplitCentreLift D)).comp (inl (D).cocycle)
private local instance : Fintype (rootsOfUnity n K) := Fintype.ofFinite _

/-- Bounded form of the right action of the split quotient. -/
def jointQuotientAction : M →* H →L[ℂ] H where
  toFun m := (R m).mkContinuous 1 (fun x => by rw [one_mul, quotient_norm C hδ])
  map_one' := by ext1 x; exact LinearMap.congr_fun (map_one R) x
  map_mul' m n := by ext1 x; exact LinearMap.congr_fun (map_mul R m n) x

/-- Convolution with a compact continuous test on the split quotient. -/
def jointQuotientOperator (g : C_c(M, ℂ)) : H →L[ℂ] H :=
  integratedIsometricAction μ (C.jointQuotientAction hδ) (quotient_norm C hδ)
    (fun x => (quotient_continuous C hδ x).aestronglyMeasurable) g
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)

local notation "P" => C.jointCoverBase hδ
private local instance : CompleteSpace P := (C.jointCoverBase_closed hδ).completeSpace_coe

theorem jointQuotientOperator_average (g : C_c(M, ℂ)) :
    C.jointCoverDiscrete hδ (C.jointQuotientOperator hδ μ (kpTraceCoefficientAverage j C.ε g)) =
    C.jointCoverDiscrete hδ (C.jointQuotientOperator hδ μ g) := by
  ext1 v
  let x := (P).starProjection v
  refine kpTraceCoefficientAverage_integral j C.ε g μ (fun y => R y x) (quotient_continuous C hδ x) ?_
  intro a y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) y
  rw [map_mul, Module.End.mul_apply]
  exact (C.jointCoverBase_map hδ z x ((P).starProjection_apply_mem v)).2 a

open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance : LocallyOfFiniteType (kpLinearScheme K 2).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin 2)).smooth
  inferInstance
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : LocallyCompactSpace E := (cov).locallyCompactSpace
private local instance : SecondCountableTopology E := (cov).secondCountableTopology
local notation "A" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D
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
variable (L : OpenSubgroup (kpFiniteAdelicCover C.datum))
    (hL : IsCompact (L : Set (kpFiniteAdelicCover C.datum)))
    (φ : C_c(kpPureArchimedeanSubgroup C.datum, ℂ))
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

/-- Anti-genuine representative of the finite level test. -/
def jointLevelGenuine : C_c(M, ℂ) :=
  kpTraceCoefficientAverage j C.ε (C.jointLevelTest α μ β ν L hL φ)

theorem jointLevelGenuine_anti : kpTraceAntiGenuine j C.ε (C.jointLevelGenuine μ β ν L hL φ α) :=
  kpTraceCoefficientAverage_anti _ _ _

theorem jointLevelGenuine_discrete (hφ : Integrable φ β) :
    C.jointCoverDiscrete hδ (C.jointQuotientOperator hδ μ (C.jointLevelGenuine μ β ν L hL φ α)) =
      C.jointLevelAverage hδ ν L hL (C.genuineArchKernel hδ β φ hφ) := by
  unfold jointLevelGenuine
  rw [C.jointQuotientOperator_average hδ μ]
  ext1 v
  exact C.jointLevelTest_integral hδ α μ β ν L hL φ hφ ((P).starProjection v)

end Langlands.KazhdanPatterson.KPTraceCoverData
