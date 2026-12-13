import Langlands.Covering.KazhdanPatterson.KPFiniteFibreMeasure
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Analysis.Local.QuotientKernelSupport

/-! # Finite invariant measure for adelic trace comparison -/

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.GroupScheme _root_.AlgebraicGeometry Filter
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NNReal CategoryTheory.MonObj

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

section General

variable {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g₀, kpNumberFieldAdelicProjection D (σ g₀) = AdelicGL.rational K r g₀)

local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "Γ" => AdelicGL.splitCentreRationalSubgroup K r
local notation "π" => kpNumberFieldAdelicProjection D

include hσ in
private theorem lift_subgroup : Γ ≤ (Δ).map π := by
  apply sup_le
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    let u : ℝ≥0ˣ := Units.map (NNReal.rpowMonoidHom ((n : ℝ)⁻¹)) t
    have hu : u ^ n = t := Units.ext (NNReal.rpow_inv_natCast_pow t.val (NeZero.ne n))
    obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D
      (AdelicGL.scalar K r (PositiveRealIdeles.full K u))
    refine ⟨x ^ n, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨x, ?_, rfl⟩), ?_⟩
    · exact ⟨_, ⟨u, rfl⟩, hx.symm⟩
    · change π (x ^ n) = AdelicGL.scalar K r (PositiveRealIdeles.full K t)
      rw [map_pow, hx, ← map_pow, ← map_pow, hu]
  · rintro _ ⟨g₀, rfl⟩
    exact ⟨σ g₀, Subgroup.mem_sup_right ⟨g₀, rfl⟩, hσ g₀⟩

include hσ in
private theorem fibre_translate (x y : D.cocycle.Extension)
    (h : LeftCosetSpace.mk Γ (π x) = LeftCosetSpace.mk Γ (π y)) :
    ∃ b : A, ∀ a : A, LeftCosetSpace.mk Δ (inl D.cocycle a * x) =
      LeftCosetSpace.mk Δ (inl D.cocycle (a * b) * y) := by
  obtain ⟨d, hd, he⟩ := lift_subgroup D σ hσ ((LeftCosetSpace.mk_eq_mk_iff Γ _ _).mp h.symm)
  let z := x * (d * y)⁻¹
  have hz : π z = 1 := by
    unfold z
    rw [map_mul, map_inv, map_mul, he, inv_mul_cancel_right, mul_inv_cancel]
  have hx : x = inl D.cocycle z.left * (d * y) := by
    rw [← (kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz]
    exact (inv_mul_cancel_right x (d * y)).symm
  refine ⟨z.left, fun a => ?_⟩
  rw [hx, ← mul_assoc, ← map_mul, ← mul_assoc,
    kpNumberFieldAdelicProjection_ker_commute D _
      (kpNumberFieldAdelicProjection_inl D (a * z.left)) d, mul_assoc]
  exact LeftCosetSpace.mk_subgroup_mul Δ ⟨d, hd⟩ _

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

variable [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private theorem coset_measurable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [PolishSpace H] [MeasurableSpace H] [BorelSpace H] (U : Subgroup H) (hu : IsClosed (U : Set H)) :
    BorelSpace (LeftCosetSpace U) ∧ MeasurableSpace.CountablySeparated (LeftCosetSpace U) := by
  let : T2Space (LeftCosetSpace U) := QuotientIntegration.leftQuotient_t2Space U hu
  let : SecondCountableTopology (LeftCosetSpace U) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (QuotientIntegration.leftQuotient_isOpenQuotientMap U)
  let hb := LeftCosetSpace.quotient_borelSpace U
  exact ⟨hb, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem linear_measure [MeasurableSpace (AdelicGL K r)] [BorelSpace (AdelicGL K r)]
    (hr : 0 < r) : ∃ vol : Measure (LeftCosetSpace Γ), IsFiniteMeasure vol ∧ vol ≠ 0 ∧
      ∀ g, MeasurePreserving (LeftCosetSpace.rightTranslate Γ g) vol vol := by
  let vol := GeneralLinearGroupPoints.splitCentreQuotientMeasure K r hr
  let : IsFiniteMeasure vol := GeneralLinearGroupPoints.isFiniteMeasure_splitCentreQuotientMeasure K r hr
  let := QuotientIntegration.isMulRightInvariant_map
    (GeneralLinearGroupPoints.splitCentreRationalSubgroupHomeomorph K r hr)
    (RestrictionSplitCentre.canonicalSubgroupHaarMeasure K (kpLinearScheme K r)
      centralSplitTorusCharacter (isConnectedReductive_generalLinear K (Fin r)))
  have hμ := GeneralLinearGroupPoints.splitCentreQuotientMeasure_isCompatible K r hr
  exact ⟨vol, inferInstance, hμ.nonzero, hμ.right_invariant⟩

include hσ hOpen hπ in
set_option maxHeartbeats 800000 in
theorem exists_kpQuotientRightInvariant (hr : 0 < r) :
    ∃ ν : Measure (KPAutomorphicQuotient D σ), IsKPQuotientRightInvariant D σ ν ∧
      ν ≠ 0 ∧ IsFiniteMeasure ν := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hc := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  let := hc.secondCountableTopology
  let := hc.locallyCompactSpace
  let := hc.t2Space
  let : PolishSpace D.cocycle.Extension := QuotientIntegration.polishSpace_of_locallyCompact_group _
  let : MeasurableSpace D.cocycle.Extension := borel _
  let : BorelSpace D.cocycle.Extension := ⟨rfl⟩
  let : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  let : PolishSpace (AdelicGL K r) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.toHomeomorph.isClosedEmbedding.polishSpace
  let : MeasurableSpace (AdelicGL K r) := borel _
  let : BorelSpace (AdelicGL K r) := ⟨rfl⟩
  obtain ⟨hb, hsep⟩ := coset_measurable Γ
    (GeneralLinearGroupPoints.isClosed_splitCentreRationalSubgroup K r hr)
  obtain ⟨vol, hfinite, hne, hright⟩ := linear_measure (K := K) hr
  let p := fun x => LeftCosetSpace.mk Γ (π x)
  let q := fun a : A => fun x => LeftCosetSpace.mk Δ (inl D.cocycle a * x)
  have hp : Continuous p := (LeftCosetSpace.continuous_mk Γ).comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have hq (a : A) : Continuous (q a) := (LeftCosetSpace.continuous_mk Δ).comp
    (continuous_const.mul continuous_id)
  obtain ⟨ν, hfin, hn, hinv⟩ := kpFiniteFibreMeasure p q hp.measurable
    ((LeftCosetSpace.mk_surjective Γ).comp (kpNumberFieldAdelicProjection_surjective D))
    (fun a => (hq a).measurable) (fibre_translate D σ hσ) vol hne
  refine ⟨ν, fun g => ?_, hn, hfin⟩
  refine hinv (· * g) (LeftCosetSpace.rightTranslate Γ (π g)) _ ?_ ?_ (hright _)
    (LeftCosetSpace.continuous_rightTranslate Δ g).measurable
  · intro x
    simp only [p, map_mul, LeftCosetSpace.rightTranslate_mk]
  · intro a x
    simp only [q, LeftCosetSpace.rightTranslate_mk, mul_assoc]

end General

/-- The nonzero finite measure and right invariance required by adelic trace comparison. -/
def KPTraceCoverMeasureStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c), 0 < r →
    letI := C.topology
    ∃ ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift),
      IsKPQuotientRightInvariant C.datum C.rationalLift ν ∧ ν ≠ 0 ∧ IsFiniteMeasure ν

theorem kpTraceCoverMeasure : KPTraceCoverMeasureStatement := by
  intro K _ _ n _ hζ r c C hr
  let := C.topology
  let := C.group
  exact exists_kpQuotientRightInvariant C.datum C.rationalLift
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) C.levels C.proj hr

end Langlands.KazhdanPatterson
