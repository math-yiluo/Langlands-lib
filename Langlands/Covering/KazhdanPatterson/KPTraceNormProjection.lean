import Langlands.Covering.KazhdanPatterson.KPTraceCoverSmoothing
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Projection of the KP quotient measure to the norm-one rational quotient -/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open scoped CategoryTheory.MonObj NNReal
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration
open scoped NNReal ENNReal
universe w
namespace Langlands.KazhdanPatterson

private theorem quotient_map_measure {E G : Type*} [Group E] [TopologicalSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Δ : Subgroup E) (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (LeftCosetSpace Δ)] [BorelSpace (LeftCosetSpace Δ)]
    [MeasurableSpace (LeftCosetSpace Γ)] [BorelSpace (LeftCosetSpace Γ)]
    (p : E →* G) (hp : Continuous p) (hs : Function.Surjective p) (hle : Δ ≤ Γ.comap p)
    (ν : Measure (LeftCosetSpace Δ)) [IsFiniteMeasure ν] (hn : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (LeftCosetSpace.rightTranslate Δ g) ν ν)
    (vol : Measure (LeftCosetSpace Γ)) [vol.Regular] (hm : vol ≠ 0)
    (hr : ∀ g, MeasurePreserving (LeftCosetSpace.rightTranslate Γ g) vol vol) :
    ∃ q : LeftCosetSpace Δ → LeftCosetSpace Γ, Continuous q ∧ (∀ x, q (mk Δ x) = mk Γ (p x)) ∧
      ∃ c : ℝ, 0 < c ∧ ν.map q = ENNReal.ofReal c • vol := by
  let f := fun x => mk Γ (p x)
  have hinv (a : Δ) (x : E) : f (a.val * x) = f x := by
    dsimp only [f]
    rw [map_mul]
    exact mk_subgroup_mul Γ ⟨_, hle a.property⟩ _
  let q := LeftCosetSpace.lift Δ f hinv
  have hc : Continuous q := continuous_lift Δ f hinv ((continuous_mk Γ).comp hp)
  refine ⟨q,hc,fun _ => rfl,?_⟩
  have hΓ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_t2Space Γ hΓ
  let := leftQuotient_locallyCompactSpace Γ
  let := (leftQuotient_isOpenQuotientMap Γ).secondCountableTopology
  let : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology (Γ : Set G)
  let : (Measure.count : Measure Γ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  have hne : ν.map q ≠ 0 := by
    intro h
    have hu := congrArg (fun m : Measure (LeftCosetSpace Γ) => m Set.univ) h
    simp only [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.coe_zero, Pi.zero_apply] at hu
    exact hn (Measure.measure_univ_eq_zero.mp hu)
  refine exists_pos_smul_eq_of_rightInvariant_quotient Γ hΓ Measure.count (ν.map q) vol hne hm ?_ hr
  intro g
  obtain ⟨a, rfl⟩ := hs g
  have he : LeftCosetSpace.rightTranslate Γ (p a) ∘ q = q ∘ LeftCosetSpace.rightTranslate Δ a := by
    funext y
    obtain ⟨x,rfl⟩ := mk_surjective Δ y
    change mk Γ (p x * p a) = mk Γ (p (x * a))
    rw [map_mul]
  have ht := (LeftCosetSpace.continuous_rightTranslate Γ (p a)).measurable
  refine ⟨ht, ?_⟩
  change Measure.map (LeftCosetSpace.rightTranslate Γ (p a)) (ν.map q) = ν.map q
  rw [Measure.map_map ht hc.measurable, he, ← Measure.map_map hc.measurable (hi a).measurable,
    (hi a).map_eq]

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction


variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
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
open AdelicGroupPoints
local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "E" => D.cocycle.Extension
local notation "S" => kpLinearScheme K r
local notation "H" => normOneSubgroup K S
local notation "Γ" => rationalNormOneSubgroup K S
local notation "π" => kpCoverProjection D
local notation "e" => GeneralLinearGroupPoints.adelicEquiv K r

/-- Project to the linear adelic group and remove the positive determinant norm. -/
def kpTraceNormProjection (hr : r ≠ 0) : E →* H :=
  let p := (kpSplitCentreQuotientProjection D hr).comp (QuotientGroup.mk' (kpSplitCentreLift D))
  ((e).symm.toMonoidHom.comp ((AdelicGL.determinantNormOne K r).subtype.comp p)).codRestrict H
    fun x => (GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm K r _).mpr (by
      change e ((e).symm (p x).val) ∈ AdelicGL.determinantNormOne K r
      rw [MulEquiv.apply_symm_apply]
      exact (p x).property)

omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
theorem kpTraceNormProjection_val (hr : r ≠ 0) (x : E) (hx : π x ∈ H) :
    (kpTraceNormProjection D hr x).val = π x := by
  have h := (GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm K r _).mp hx
  change e ((e).symm (kpNumberFieldAdelicProjection D x)) ∈ AdelicGL.determinantNormOne K r at h
  rw [MulEquiv.apply_symm_apply] at h
  exact congrArg (e).symm (kpSplitCentreQuotientProjection_val_of_normOne D hr x h)

include hOpen hπ hσ in
theorem exists_kpTraceQuotientProjection (hr : r ≠ 0) (ν : Measure (KPAutomorphicQuotient D σ))
    [IsFiniteMeasure ν] (hn : ν ≠ 0) (hi : IsKPQuotientRightInvariant D σ ν) :
    letI := D.adelicTopology
    ∃ q : KPAutomorphicQuotient D σ → NormOneRationalQuotient K S, Continuous q ∧
      (∀ x, q (mk Δ x) = mk Γ (kpTraceNormProjection D hr x)) ∧
      ∃ c : ℝ, 0 < c ∧ ν.map q = ENNReal.ofReal c • normOneRationalQuotientHaarMeasure K S := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  let p := kpTraceNormProjection D hr
  let hred := isConnectedReductive_generalLinear K (Fin r)
  let := adelicHaarUnimodularity.1 K S hred.smooth hred.connectedSpace
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    exact (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (continuous_subtype_val.comp ((kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr).continuous.comp
        ((QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous)))
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := kpCoverProjection_surjective D y.val
    exact ⟨x, Subtype.ext ((kpTraceNormProjection_val D hr x (hx.symm ▸ y.property)).trans hx)⟩
  refine quotient_map_measure Δ Γ p hp hs ?_ ν hn hi _ (normOneRationalQuotientHaarMeasure_ne_zero K S)
    (measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure K S)
  apply sup_le
  · intro x hx
    have he : (QuotientGroup.mk' (kpSplitCentreLift D)) x = 1 := QuotientGroup.eq_one_iff _ |>.mpr hx
    have hp1 : p x = 1 := by
      apply Subtype.ext
      change (e).symm (kpSplitCentreQuotientProjection D hr (QuotientGroup.mk' (kpSplitCentreLift D) x)).val = 1
      rw [he, map_one, OneMemClass.coe_one, map_one]
    exact Subgroup.mem_comap.mpr (hp1.symm ▸ (Γ).one_mem)
  · rw [← range_kpCoverRationalLift D σ]
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := a.property
    have ha := isRationalLift_kpCoverRationalLift D σ hσ a
    refine ⟨b, Subtype.ext ?_⟩
    rw [kpTraceNormProjection_val D hr _ (ha.symm ▸ rationalSubgroup_le_normOneSubgroup K S a.property), ha]
    exact hb

end Langlands.KazhdanPatterson
