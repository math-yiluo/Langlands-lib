import Langlands.Covering.KazhdanPatterson.KPTraceCuspidalBound
import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient
import Langlands.Global.AdelicGLDeterminantNormOne
import Mathlib.MeasureTheory.Measure.Support

/-! # Smooth cuspidal images on the Kazhdan–Patterson quotient -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe w z
open scoped CategoryTheory.MonObj NNReal
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped ENNReal

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

open private scalarSection determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open AdelicBlockDeterminantCharacter AdelicGroupPoints
local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "q" => LeftCosetSpace.mk Δ
local notation "E" => D.cocycle.Extension

/-- Normalization by a lift of the section of the determinant norm. -/
def kpTraceNormalize (s : ℝ≥0ˣ →* E) (x : E) : E :=
  (s (determinantNorm K r (kpNumberFieldAdelicProjection D x)))⁻¹ * x

include hOpen hπ in
/-- The norm-one subgroup of the cover maps onto the automorphic quotient. -/
theorem kpTrace_normOne_surjective (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (u : KPAutomorphicQuotient D σ) :
    ∃ y, kpCoverProjection D y ∈ normOneSubgroup K (kpLinearScheme K r) ∧ q y = u := by
  obtain ⟨s, _, hp, hz⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  obtain ⟨x, rfl⟩ := mk_surjective Δ u
  refine ⟨kpTraceNormalize D s x, ?_, ?_⟩
  · apply (GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm K r _).mpr
    change determinantNorm K r (GeneralLinearGroupPoints.adelicEquiv K r
      (kpCoverProjection D (kpTraceNormalize D s x))) = 1
    rw [kpCoverProjection_apply, MulEquiv.apply_symm_apply, kpTraceNormalize,
      map_mul, map_inv, hp, map_mul, map_inv, determinantNorm_scalarSection hr, inv_mul_cancel]
  · have hs (t) : (s t)⁻¹ ∈ Δ := by
      apply (le_sup_left : kpSplitCentreLift D ≤ Δ)
      rw [hz]
      exact s.range.inv_mem ⟨t, rfl⟩
    exact mk_subgroup_mul Δ ⟨_, hs _⟩ x

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

include hOpen hπ hν in
/-- Right invariance and nonvanishing imply full support. -/
theorem kpTrace_openPosMeasure (hne : ν ≠ 0) :
    letI := D.adelicTopology
    ν.IsOpenPosMeasure := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : SecondCountableTopology E :=
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).secondCountableTopology
  letI : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  obtain ⟨u, hu⟩ := Measure.nonempty_support hne
  obtain ⟨x, rfl⟩ := mk_surjective Δ u
  constructor
  rintro U hU ⟨v, hv⟩
  obtain ⟨y, rfl⟩ := mk_surjective Δ v
  have hy : rightTranslate Δ (x⁻¹ * y) (q x) ∈ U := by
    rwa [rightTranslate_mk, mul_inv_cancel_left]
  rw [← (hν (x⁻¹ * y)).measure_preimage hU.measurableSet.nullMeasurableSet]
  exact ((Measure.mem_support_iff_forall _).mp hu _
    ((hU.preimage (continuous_rightTranslate Δ _)).mem_nhds hy)).ne'

open AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors RepresentationGrowth
variable {d N : ℕ} (hs : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hc : AdelicDifferentialCommutator K (kpLinearScheme K r) hs)
  (ρ : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

include hOpen hπ hσ hν in
/-- The Hilbert–Schmidt criterion on the automorphic quotient of the cover. -/
theorem exists_kpTraceCoverSmoothing (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν] (hN : 0 < N) :
    letI := D.adelicTopology
    ∃ (P : StandardParabolicFamily K (kpLinearScheme K r))
      (lifts : CoverStandardRadicalLifts P (kpCoverProjection D) (kpCoverRationalLift D σ)),
      ∀ T : H →L[ℂ] Lp ℂ 2 ν, HasSmoothCuspidalImage hs hc ρ P lifts q T → IsHilbertSchmidt T := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  letI := kpTrace_openPosMeasure D hOpen hπ σ hν hne
  refine exists_cuspidalImage_hilbertSchmidt hs hc ρ
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D σ hσ) (isConnectedReductive_generalLinear K (Fin r))
    hN q ?_ (kpTrace_normOne_surjective D hOpen hπ σ hr hA)
  intro a y
  have ha : kpCoverRationalLift D σ a ∈ σ.range := by
    rw [← range_kpCoverRationalLift D σ]
    exact ⟨a, rfl⟩
  exact mk_subgroup_mul Δ ⟨_, (le_sup_right : σ.range ≤ Δ) ha⟩ y

end Langlands.KazhdanPatterson
