import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedTensor
import Langlands.Covering.KazhdanPatterson.KPTraceCoverProjection
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSupport

/-! # The determinant norm splitting on the adelic cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe w
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula KTheory
open scoped NNReal Classical
open private scalarSection determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {n : ℕ} [NeZero n] {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance
open AdelicBlockDeterminantCharacter AdelicGroupPoints
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "P" => kpNumberFieldAdelicProjection D
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
variable (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)

include hOpen hπ hr hA in
private theorem exists_cover_split :
    ∃ d : E ≃ₜ* ℝ≥0ˣ × M, ∀ g, d g = (determinantNorm K r (P g), q g) := by
  let := D.adelic_isTopologicalGroup hOpen
  let := (cov).t2Space
  let := (cov).locallyCompactSpace
  let := (cov).secondCountableTopology
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc,hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  obtain ⟨j,_,hj,hker⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  let δ := (determinantNorm K r).toMonoidHom.comp P
  have hc : Continuous δ := (determinantNorm K r).continuous.comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have hdj (t) : δ (j t) = t := by
    change determinantNorm K r (P (j t)) = t
    rw [hj, determinantNorm_scalarSection hr]
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  exact exists_kpTraceSplitEquiv δ q j hc hq (QuotientGroup.mk'_surjective _) hdj
    (by rw [QuotientGroup.ker_mk', hker])

/-- The adelic cover in determinant norm and split centre quotient coordinates. -/
def kpTraceCoverSplit : E ≃ₜ* ℝ≥0ˣ × M :=
  (exists_cover_split D hOpen hπ hr hA).choose

local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA

theorem kpTraceCoverSplit_apply (g : E) : d g = (determinantNorm K r (P g), q g) :=
  (exists_cover_split D hOpen hπ hr hA).choose_spec g

theorem kpTraceCoverSplit_average (α : Measure ℝ≥0ˣ) [α.IsMulRightInvariant] (c : ℂ) (k : E → ℂ) :
    kpTraceIsSplitAverage D α (fun y => c⁻¹ * k y) (kpTraceNormalizedSplit d α c k) := by
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨j,_,hj,hker⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  have hdj (t) : determinantNorm K r (P (j t)) = t := by rw [hj, determinantNorm_scalarSection hr]
  have he (t) : d (j t) = (t,1) := by
    have hqj : q (j t) = 1 := (QuotientGroup.eq_one_iff _).mpr (by rw [hker]; exact ⟨t,rfl⟩)
    rw [kpTraceCoverSplit_apply, hdj, hqj]
  refine ⟨j,hdj,hker,fun g => ?_⟩
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have h := kpTraceSplitAverage_apply d α j he (fun y => c⁻¹ * k y) g
  rw [kpTraceCoverSplit_apply] at h
  exact h

theorem kpTraceCoverSplit_antiGenuine (α : Measure ℝ≥0ˣ) [α.IsMulRightInvariant]
    (ε : FaithfulCoefficientCharacter A) (c : ℂ)
    {u : ∀ v, (D.localCocycle v).Extension → ℂ} (hu : D.IsGenuineLocalFactors ε.val⁻¹ u) :
    kpTraceAntiGenuine ((q).comp (inl D.cocycle)) ε
      (kpTraceNormalizedSplit d α c (D.restrictedTensor u)) := by
  obtain ⟨j,_,_,hj⟩ := kpTraceCoverSplit_average D hOpen hπ hr hA α c (D.restrictedTensor u)
  intro a m
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
  rw [MonoidHom.comp_apply,← map_mul,hj,hj,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center a) (j t),
    mul_assoc, hu.restrictedTensor_inl_mul]
  exact mul_left_comm _ _ _

end Langlands.KazhdanPatterson
