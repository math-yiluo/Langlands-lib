import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanWindow
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanStages
import Langlands.Covering.KazhdanPatterson.KPTraceSplitCentralizer
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
open Filter
open scoped _root_.Topology CompactlySupported
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
local notation "z" => splitHeight K hK hρ
local notation "A₀" => AdelicGroupPoints K GLG
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
local notation "J" => splitQuotientCutoff K hK hρ
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "R" => kpTraceNormOneEmbedding K 2
variable {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
local notation "p" => kpSplitCentreQuotientProjection C.datum (Nat.succ_ne_zero 1)
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap C.datum C.levels C.proj (Nat.succ_ne_zero 1)
local notation "P₀" => kpNumberFieldAdelicProjection C.datum
local notation "Z" => jordanCentralizer K
local notation "q₀" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
local notation "τ" => (q₀).comp C.rationalLift
local notation "O" => rationalClassPeriod Δ R ν₀
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2

/-- Conjugation along the Jordan orbit with the translated single height bound. -/
def jordanOrbitalTest (v : H → ℂ) (r : ℝ) (x : LeftQuotient Z) : ℂ :=
  if z (translatedBase K b x.out) ≤ r then v x.out else 0

local notation "W" => jordanOrbitalTest hK hρ b

theorem jordanOrbitalTest_mk {v : H → ℂ} (hv : ∀ y : Z, ∀ g, v (y.val * g) = v g)
    (r : ℝ) (g : H) : W v r (leftQuotientMap Z g) =
      if z (translatedBase K b g) ≤ r then v g else 0 := by
  let w := descend Z (fun x => if z (translatedBase K b x) ≤ r then v x else 0)
    (fun y x => by rw [translatedHeight_jordanCentralizer hK hρ b y.property, hv y])
  exact congrArg w (Quotient.out_eq (leftQuotientMap Z g))

theorem eventually_jordanOrbitalTest_eq (a : Kˣ) {v : H → ℂ} (hv : ∀ y : Z, ∀ g, v (y.val * g) = v g)
    {A : Set (↥H)} (hA : IsCompact A) (hs : ∀ g, v g ≠ 0 → g⁻¹ * R (jordanElement a) * g ∈ A) :
    ∀ᶠ r : ℝ in atTop, ∀ g, W v r (leftQuotientMap Z g) = cutoffConjugator Δ (J b r) v g := by
  filter_upwards [eventually_jordan_window K hK hρ b a hA] with r hr
  intro g
  rw [jordanOrbitalTest_mk hK hρ b hv]
  by_cases hg : v g = 0
  · simp only [cutoffConjugator,Set.indicator,hg,ite_self]
  simp only [cutoffConjugator,Set.indicator,Set.mem_preimage,hr g (hs g hg)]

theorem jordanCentralizer_iff (a : Kˣ) (g : H) :
    g ∈ Z ↔ g⁻¹ * R (jordanElement a) * g = R (jordanElement a) := by
  rw [← twistedCentralizer_jordanElement K a]
  rfl

/-- The ordinary test as a function of the conjugating element. -/
def ordinaryJordanTest (F : H → ℂ) (a : Kˣ) (g : H) := F (g⁻¹ * R (jordanElement a) * g)

theorem ordinaryJordanTest_invariant (F : H → ℂ) (a : Kˣ) (y : Z) (g : H) :
    ordinaryJordanTest F a (y.val * g) = ordinaryJordanTest F a g := by
  unfold ordinaryJordanTest
  rw [mul_inv_rev,mul_assoc g⁻¹,mul_assoc g⁻¹,← mul_assoc (y.val⁻¹ * R (jordanElement a)),
    (jordanCentralizer_iff a _).mp y.property,← mul_assoc]


/-- Goodness makes a lifted Jordan test invariant under the same adelic centralizer. -/
theorem coverJordanTest_invariant (U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))
    (a : Kˣ) (ha : IsGoodCoverElement P₀ (C.rationalLift (jordanElement a))) (y : Z) (g : H) :
    coverConjugatorTest C (jordanElement a) U (y.val * g) =
      coverConjugatorTest C (jordanElement a) U g := by
  obtain ⟨l,hl⟩ := (hop).surjective y.val
  have hc : Commute (p l) (p (τ (jordanElement a))) := by
    rw [hl,coverRational_projection]
    have hmem : y.val ∈ twistedCentralizer (MonoidHom.id _) (R (jordanElement a)) := by
      rw [twistedCentralizer_jordanElement K a]
      exact y.property
    rw [twistedCentralizer_id,Subgroup.mem_centralizer_singleton_iff] at hmem
    exact hmem
  have h : Commute l (τ (jordanElement a)) :=
    kpTraceGood_splitCentre C.datum (Nat.succ_ne_zero 1) ha l hc
  unfold coverConjugatorTest
  simp only [Function.comp_apply,← hl,liftedConjugate_mul _ C.periodProjection_central]
  rw [mul_assoc,← h.eq,inv_mul_cancel_left]

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
variable (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (jordanCentralizer K) μN)
    (hfin : m.rational Set.univ ≠ ⊤) (F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ))
include hν hfin

theorem eventually_ordinaryJordanClass (a : Kˣ) :
    ∀ᶠ r : ℝ in atTop, Integrable (W (ordinaryJordanTest F a) r) m.orbital ∧
      O F (J b r) (jordanClass a) = m.orbitalTerm (W (ordinaryJordanTest F a) r) := by
  filter_upwards [eventually_jordanOrbitalTest_eq hK hρ b a (ordinaryJordanTest_invariant F a)
    F.hasCompactSupport (fun _ h => subset_tsupport F h)] with r hr
  exact m.rationalClassPeriod_eq hν hfin kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range (jordanElement a) (jordanCentralizer_iff a) F
    (isCompact_splitQuotientCutoff K hK hρ b r) _ hr

theorem eventually_coverJordanClass (U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))
    (a : Kˣ) (ha : IsGoodCoverElement P₀ (C.rationalLift (jordanElement a))) :
    ∀ᶠ r : ℝ in atTop, Integrable (W (coverConjugatorTest C (jordanElement a) U) r) m.orbital ∧
      coveringClassPeriod C U (J b r) (jordanClass a) =
        m.orbitalTerm (W (coverConjugatorTest C (jordanElement a) U) r) := by
  have hs (g : H) (hg : coverConjugatorTest C (jordanElement a) U g ≠ 0) :
      g⁻¹ * R (jordanElement a) * g ∈ (p) '' tsupport U :=
    ⟨liftedConjugate p (hop).surjective (τ (jordanElement a)) g,subset_tsupport U hg,
      by rw [projection_liftedConjugate,coverRational_projection]⟩
  filter_upwards [eventually_jordanOrbitalTest_eq hK hρ b a (coverJordanTest_invariant U a ha)
    (U.hasCompactSupport.image (hop).continuous) hs] with r hr
  exact m.projectedClassPeriod_eq hν hfin kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range hop C.periodProjection_central (coverRational_projection C)
    (jordanElement a) (jordanCentralizer_iff a) U (isCompact_splitQuotientCutoff K hK hρ b r) _ hr

/-- The entire ordinary Jordan sum in common orbital coordinates. -/
theorem eventually_ordinaryJordanPeriod_orbital :
    ∀ᶠ r : ℝ in atTop, ordinaryJordanPeriod F (J b r) =
      ∑ a ∈ jordanIndices (ordinaryClasses K F), m.orbitalTerm (W (ordinaryJordanTest F a) r) := by
  filter_upwards [(eventually_all_finset (jordanIndices (ordinaryClasses K F))).mpr
    (fun a _ => eventually_ordinaryJordanClass hK hρ b hν m hfin F a)] with r hr
  exact Finset.sum_congr rfl fun a ha => (hr a ha).2

/-- The covering sum uses the same quotient and single bound, restricted to good lifts. -/
theorem eventually_coverJordanPeriod_orbital (hu : kpTraceAntiGenuine ((q₀).comp
    (NormalizedTwoCocycle.Extension.inl C.datum.cocycle)) C.ε U) :
    ∀ᶠ r : ℝ in atTop, coverJordanPeriod C U (J b r) =
      ∑ a ∈ goodJordanIndices C U, m.orbitalTerm (W (coverConjugatorTest C (jordanElement a) U) r) := by
  filter_upwards [eventually_coverJordanPeriod_eq_good hK hρ b hν hu,
    (eventually_all_finset (goodJordanIndices C U)).mpr
      (fun a ha => eventually_coverJordanClass hK hρ b hν m hfin U a (Finset.mem_filter.mp ha).2)]
      with r he hr
  exact he.trans (Finset.sum_congr rfl fun a ha => (hr a ha).2)

end Langlands.KazhdanPatterson.RankTwoMoments
