import Langlands.Covering.KazhdanPatterson.KPJointLevelGenuine
import Langlands.Analysis.SphericalIntegratedAction
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # The positive square of the genuine level test -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Analysis
open scoped CompactlySupported
open private compactlySupportedStar compactlySupportedStar_apply inner_compactlySupportedStar
  from Langlands.Analysis.SphericalIntegratedAction

section Square
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

/-- Convolution with the adjoint test on the right. -/
def kpTraceRightSquare (g : C_c(G, ℂ)) : C_c(G, ℂ) :=
  compactlySupportedMulConvolution μ g (compactlySupportedStar g)

theorem kpTraceRightSquare_apply (g : C_c(G, ℂ)) (x : G) :
    kpTraceRightSquare μ g x = ∫ y, g y * star (g (x⁻¹ * y)) ∂μ := by
  simp only [kpTraceRightSquare, compactlySupportedMulConvolution_apply,
    compactlySupportedStar_apply, mul_inv_rev, inv_inv]

theorem kpTraceRightSquare_anti {A : Type*} [CommGroup A] (j : A →* G)
    (ε : FaithfulCoefficientCharacter A) {g : C_c(G, ℂ)} (hg : kpTraceAntiGenuine j ε g) :
    kpTraceAntiGenuine j ε (kpTraceRightSquare μ g) := by
  intro a x
  rw [kpTraceRightSquare_apply, kpTraceRightSquare_apply, ← integral_const_mul,
    ← integral_mul_left_eq_self (μ := μ) (fun y => g y * star (g ((j a * x)⁻¹ * y))) (j a)]
  simp only [hg a, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem kpTraceRightSquare_operator [μ.IsInvInvariant]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : G →* (V →L[ℂ] V)) (hn : ∀ y x, ‖π y x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun y => π y x) (g : C_c(G, ℂ)) :
    let T := compactlySupportedIntegratedAction μ π hn hc
    T (kpTraceRightSquare μ g) = T g * (T g).adjoint := by
  dsimp only [kpTraceRightSquare]
  rw [compactlySupportedIntegratedAction_convolution]
  congr 1
  ext1 x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_compactlySupportedStar μ π hn hc g y x).symm

end Square
end Langlands.KazhdanPatterson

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
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable [IsFiniteMeasure δ]
    (τ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [τ.IsHaarMeasure]
open private quotient_norm quotient_continuous from Langlands.Covering.KazhdanPatterson.KPJointCoverOperator

theorem jointQuotientOperator_rightSquare [τ.IsMulRightInvariant] (g : C_c(M, ℂ)) :
    let T := C.jointQuotientOperator hδ τ g
    C.jointQuotientOperator hδ τ (kpTraceRightSquare τ g) = T * T.adjoint := by
  have : τ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant τ
  exact kpTraceRightSquare_operator τ (C.jointQuotientAction hδ) (quotient_norm C hδ)
    (quotient_continuous C hδ) g

namespace CoverPeriodModel
variable {C hδ τ} (A : C.CoverPeriodModel hδ τ) {V : Finset (FinitePlace K)}
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (1+1))))
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- Continuous line data for a right square and the corresponding one-sided
geometric bound on the compact exhaustion. -/
def HasSquareBound (g : C_c(M, ℂ)) : Prop :=
  ∃ (I : Type) (_ : MeasurableSpace I) (_ : MeasurableSingletonClass I) (_ : Countable I)
    (F : A.ContinuousLineData (I := I) hv (C.jointQuotientOperator hδ τ (kpTraceRightSquare τ g)) B)
    (c : ℝ), ∀ᶠ r in atTop, (C.coveringPeriod (kpTraceRightSquare τ g) (B r) - F.mainTerm r).re ≤ c

variable {A hv B}

theorem HasSquareBound.discrete {g : C_c(M, ℂ)} (h : A.HasSquareBound hv B g)
    (hτ : C.ProjectionMeasure (δ₀) τ)
    (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    (hg : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε g) :
    IsHilbertSchmidt (C.jointCoverDiscrete hδ (C.jointQuotientOperator hδ τ g)) := by
  obtain ⟨I,m,s,t,F,c,hc⟩ := h
  have : τ.IsMulRightInvariant := hτ.2.1
  exact (F.discrete_square hτ hm hb ho (kpTraceRightSquare τ g) g
    (kpTraceRightSquare_anti τ _ _ hg) (fun _ => rfl) (T := C.jointQuotientOperator hδ τ g)
    (fun _ => rfl) (C.jointQuotientOperator_rightSquare hδ τ g) hc).1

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
variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)]
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (β : Measure (kpPureArchimedeanSubgroup C.datum)) [β.IsHaarMeasure]
    (ν : Measure (kpFiniteAdelicCover C.datum)) [ν.IsHaarMeasure]
variable (L : OpenSubgroup (kpFiniteAdelicCover C.datum))
    (hL : IsCompact (L : Set (kpFiniteAdelicCover C.datum)))
    (φ : C_c(kpPureArchimedeanSubgroup C.datum, ℂ))
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

theorem HasSquareBound.levelAverage
    (h : A.HasSquareBound hv B (C.jointLevelGenuine τ β ν L hL φ α))
    (hτ : C.ProjectionMeasure (δ₀) τ)
    (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    (hφ : Integrable φ β) :
    IsHilbertSchmidt (C.jointLevelAverage hδ ν L hL (C.genuineArchKernel hδ β φ hφ)) := by
  rw [← C.jointLevelGenuine_discrete hδ τ β ν L hL φ α hφ]
  exact h.discrete hτ hm hb ho (C.jointLevelGenuine_anti τ β ν L hL φ α)

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
