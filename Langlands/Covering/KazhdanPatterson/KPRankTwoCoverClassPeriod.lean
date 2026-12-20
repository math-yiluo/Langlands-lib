import Langlands.Covering.KazhdanPatterson.KPRankTwoProjectedClassPeriod
import Langlands.Covering.KazhdanPatterson.KPJointCoverPeriod
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison
import Langlands.Covering.KazhdanPatterson.KPTraceSplitRational

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero r
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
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
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
private local instance : T2Space (N) := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K (r+1)
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "X₀" => RationalGL K (r+1)
local notation "Z" => twistedCentralizer (MonoidHom.id _)

theorem coverRational_projection (x : X₀) : p (τ x) = R x :=
  Subtype.ext (kpSplitCentreQuotientProjection_rational D σ hσ hr x)

theorem finite_coverClassSupport (u : C_c(M, ℂ)) : (rationalClassSupport τ u).Finite :=
  finite_rationalClassSupport (τ) ((N).subtype.comp p) (continuous_subtype_val.comp (hop).continuous)
    (kpSplitCentreQuotientProjection_rational D σ hσ hr) u

/-- Rational conjugacy classes whose covering conjugates meet the nonzero locus of the test. -/
def coveringClasses (u : C_c(M, ℂ)) : Finset (ConjClasses (X₀)) := (finite_coverClassSupport C u).toFinset

/-- One class contribution on the covering side, measured on the ordinary quotient. -/
def coveringClassPeriod (u : M → ℂ) (B : Set Y) (d : ConjClasses (X₀)) : ℂ :=
  projectedClassPeriod Δ p (hop).surjective τ (ordinaryPeriodMeasure K r) u B d

theorem coveringPeriod_eq_sum (u : C_c(M, ℂ)) {B : Set Y} (hB : IsCompact B) :
    C.coveringPeriod u B = ∑ d ∈ coveringClasses C u, coveringClassPeriod C u B d := by
  have hinj : Function.Injective (τ) := by
    intro x y hxy
    apply kpTraceNormOneEmbedding_injective (K := K) (r := r+1)
    rw [← coverRational_projection C, ← coverRational_projection C, hxy]
  have hΓ : (τ).range = Γ := (MonoidHom.map_range (q) (σ)).symm
  let : T1Space (N) := T2Space.t1Space
  let : T2Space Y := leftQuotient_t2Space (Δ) Subgroup.isClosed_of_discreteTopology
  let : IsFiniteMeasureOnCompacts (ordinaryPeriodMeasure K r) := by
    constructor
    intro A hA
    unfold ordinaryPeriodMeasure
    rw [Measure.map_apply (kpTraceLinearQuotientHomeomorph K r).measurable hA.measurableSet]
    exact ((kpTraceLinearQuotientHomeomorph K r).isCompact_preimage.mpr hA).measure_lt_top
  exact kpProjectedPeriod_eq_sum (hop).surjective hinj hΓ kpTraceNormOneEmbedding_range
    (coverRational_projection C) C.periodProjection_central C.periodProjection_map hop
    (ordinaryPeriodMeasure K r) u (fun _ h => (finite_coverClassSupport C u).mem_toFinset.mpr h) hB

omit [NeZero n] in
theorem mem_powerCentralizer_iff (x : X₀) (hx : IsRegularSemisimple (x ^ n)) (g : N) :
    g ∈ Z (R x) ↔ g⁻¹ * R (x ^ n) * g = R (x ^ n) := by
  change g ∈ Z (R x) ↔ g ∈ Z (R (x ^ n))
  rw [twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  change Commute g (R x) ↔ Commute g (R (x ^ n))
  rw [← commute_map_iff (N).subtype_injective, ← commute_map_iff (N).subtype_injective]
  change Commute g.val (AdelicGL.rational K (r+1) x) ↔
    Commute g.val (AdelicGL.rational K (r+1) (x ^ n))
  rw [map_pow, commute_rational_pow_iff hx]

/-- For a regular power, the projected summand is the periodization on the ordinary
centralizer quotient of the orbital function of the covering test. -/
theorem coveringClassPeriod_power (u : M → ℂ) (B : Set Y) (x : X₀)
    (hx : IsRegularSemisimple (x ^ n)) :
    coveringClassPeriod C u B (ConjClasses.mk (x ^ n)) =
      ∫ y in B, rationalOrbitSeries Δ (Z (R x))
        (kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx) u) y
          ∂ordinaryPeriodMeasure K r := by
  unfold coveringClassPeriod projectedClassPeriod
  rw [projectedClassKernel_eq_series (hop).surjective kpTraceNormOneEmbedding_range
    (coverRational_projection C) kpTraceNormOneEmbedding_injective (Z (R x)) (x ^ n)
    (mem_powerCentralizer_iff x hx) u (f := kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx
      (kpTrace_good_power C hx) u) (fun g => ?_)]
  exact (kpTraceProjectedOrbit_mk D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx) u g).trans
    (by rw [map_one, one_mul]; rfl)

end Langlands.KazhdanPatterson.RankTwoMoments
