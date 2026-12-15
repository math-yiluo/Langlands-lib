import Langlands.Covering.KazhdanPatterson.KPTraceCenterFinite
import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter
import Langlands.Covering.CentralCoverQuotientEigen
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Central labels for trace smoothing on the KP cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open scoped _root_.InnerProductSpace

private theorem countable_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SecondCountableTopology H] {B : Set (Submodule ℂ H)} (hne : ∀ X ∈ B, X ≠ ⊥)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) : Countable B := by
  choose x hx hx0 using fun X : B => Submodule.exists_mem_ne_zero_of_ne_bot (hne X X.property)
  let U (X : B) := Metric.ball (x X) (‖x X‖ / 2)
  have hdis : Pairwise fun X Y => Disjoint (U X) (U Y) := by
    intro X Y hxy
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := norm_sub_sq (𝕜 := ℂ) (x X) (x Y)
    rw [(ho X.property Y.property (fun he => hxy (Subtype.ext he))).inner_eq (hx X) (hx Y),
      map_zero] at h
    nlinarith [norm_nonneg (x X - x Y),sq_nonneg (‖x X‖ - ‖x Y‖)]
  exact hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun X => ⟨x X,Metric.mem_ball_self (half_pos (norm_pos_iff.mpr (hx0 X)))⟩)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin (r+1))).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
local notation "Zs" => AdelicEnvelopingCenter K S hs

/-- All the genuine summands at each label have the same weak central eigenvalues. -/
def TraceCentralLabels :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q), IsKPQuotientRightInvariant C.datum C.rationalLift ν →
      Set (Submodule ℂ (Lp ℂ 2 ν)) → (Submodule ℂ (Lp ℂ 2 ν) → ℝ) → Prop :=
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  letI := C.datum.adelic_isTopologicalGroup C.levels
  fun ν hν B d => ∃ horb : ∀ x, Continuous fun g => quotientRightRegular Δ ν hν g x,
    ∃ a : ℝ → Zs → ℂ, ∀ X ∈ B, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
      X ≤ quotientCentralEigenspace cov hs hc Δ ν hν horb (a (d X))

/-- Orthogonal irreducible decompositions admit central labels. -/
theorem exists_traceCentralLabels :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
      (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
      B.Pairwise (fun X Y => X ⟂ Y) → ∃ d, C.TraceCentralLabels ν hν B d := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hfin B hB ho
  let : BorelSpace Q := ⟨rfl⟩
  let := (cov).secondCountableTopology
  let := (leftQuotient_isOpenQuotientMap Δ).secondCountableTopology
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace.CountablyGenerated Q := inferInstance
  let : SecondCountableTopology (Lp ℂ 2 ν) := Lp.SecondCountableTopology
  let : Countable B := countable_orthogonal (fun X h => (hB X h).2.1) ho
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have horb : ∀ x, Continuous fun g => quotientRightRegular Δ ν hν g x :=
    continuous_kpL2RightAction_orbit hν hσ C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property)
  have h (X : B) := hB X X.property
  choose χ hχ using fun X : B => exists_le_quotientCentralEigenspace cov hs hc Δ ν hν horb
    (isConnectedReductive_generalLinear K (Fin (r+1))) X.val (h X).1 (h X).2.1 (h X).2.2.1
    (h X).2.2.2
  let : Countable (Set.range χ) := (Set.countable_range χ).to_subtype
  obtain ⟨u,hu⟩ := exists_injective_nat (Set.range χ)
  let e (z : Set.range χ) : ℝ := u z
  have hei : Function.Injective e := fun i j he => hu (Nat.cast_injective (R := ℝ) he)
  let b (X : B) := e (Set.rangeFactorization χ X)
  let d := Function.extend (Subtype.val : B → _) b 0
  let a := Function.extend e (Subtype.val : Set.range χ → _) 0
  refine ⟨d,horb,a,fun X hX _ => ?_⟩
  have hd : d X = b ⟨X,hX⟩ := Subtype.val_injective.extend_apply b 0 ⟨X,hX⟩
  have ha : a (b ⟨X,hX⟩) = χ ⟨X,hX⟩ := hei.extend_apply _ _ (Set.rangeFactorization χ ⟨X,hX⟩)
  rw [hd,ha]
  exact hχ ⟨X,hX⟩

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Smoothing holds simultaneously on every central label. -/
theorem traceLevelSmoothing_of_centralLabels (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ), ν ≠ 0 →
      C.TraceCentralLabels ν hν B d → ∀ t, C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hfin B d hne hl t
  obtain ⟨horb,a,ha⟩ := hl
  let : BorelSpace Q := ⟨rfl⟩
  let : ν.IsOpenPosMeasure := kpTrace_openPosMeasure C.datum C.levels C.proj C.rationalLift hν hne
  have hle : kpLabelSpace hν C.ε.val B d t ≤ quotientCentralEigenspace cov hs hc Δ ν hν horb (a t) := by
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun X hX => ?_)
      (isClosed_quotientCentralEigenspace _ _ _ _ _ _ _ _)
    rw [← hX.2.2]
    exact ha X hX.1 hX.2.1
  apply C.traceLevelSmoothing_of_centerFinite hr h1 V D m hv ν hν B d t hne
  intro N z hz f hf he
  apply C.traceCenterFinite_of_eigen f
  refine ⟨hf.2.choose,fun Z => ⟨a t Z,?_⟩⟩
  exact coverEnvelopingValue_of_quotientCentralEigenspace cov hs hc Δ ν hν horb
    (isConnectedReductive_generalLinear K (Fin (r+1))) (a t) z (hle hz) f hf.2.choose he Z

end Langlands.KazhdanPatterson.KPTraceCoverData
