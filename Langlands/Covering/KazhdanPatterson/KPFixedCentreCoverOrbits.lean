import Langlands.Covering.KazhdanPatterson.KPNonellipticWindow
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPDensityInvariantImplications
import Langlands.Covering.KazhdanPatterson.KPRegularSliceStabilizer
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Nonelliptic vanishing on the two centralizer quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration BaseChange TraceFormula
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
local notation "G" => GeneralLinear r F
local notation "E" => σ.Extension
local notation "p" => projection σ
local notation "Z" => twistedCentralizer (MonoidHom.id E)

/-- For a good element the projection induces a homeomorphism between the
two spaces of conjugators modulo the corresponding centralizers. -/
def kpGoodOrbitEquiv (y : E) (hg : IsGoodCoverElement p y) :
    letI := D.topology
    LeftQuotient (Z y) ≃ₜ LeftQuotient (glCentralizer (p y)) := by
  let := D.topology
  let := D.isTopologicalGroup
  exact leftQuotientHomeomorphOfOpenHom p _ _ (goodCoverTwistedCentralizer_eq_comap p y hg)
    D.continuous_projection D.isOpenMap_projection (fun g => ⟨sectionMap σ g, by simp⟩)

open private isMulRightInvariant_of_central_power from Langlands.Covering.KazhdanPatterson.KPRegularSliceStabilizer

/-- Vanishing of orbital integrals on the cover with compatible measures
implies vanishing on the base quotient with every regular invariant measure. -/
theorem HasZeroKPNonellipticOrbits.vanishing [NeZero n] :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace E := borel _
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure E) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {f : E → ℂ},
      HasZeroKPNonellipticOrbits σ μ f → HasVanishingNonEllipticCoverOrbitalIntegrals σ f := by
  let := D.topology
  let := D.isTopologicalGroup
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ _ _ f hf y hr hne hs ν₀ hreg hr₀
  by_cases hzero : ν₀ = 0
  · subst ν₀
    exact integral_zero_measure _
  have hg : IsGoodCoverElement p y := by
    intro x hx
    have hx' : p x ∈ glCentralizer (p y) := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact hx
    have h := (show Commute (inl σ x.left) y from
      (show Commute y (inl σ x.left) from Subgroup.mem_center_iff.mp (σ.inl_mem_center _) y).symm)
      |>.mul_left (hs _ hx')
    rwa [show inl σ x.left * sectionMap σ (p x) = x from NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ x] at h
  let C := Z y
  let B := glCentralizer (p y)
  have hC : IsClosed (C : Set E) := isClosed_twistedCentralizer (MonoidHom.id E) continuous_id y
  have hB : IsClosed (B : Set G) := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id (p y)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology ↥(C : Set E))
  let : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology ↥(B : Set G))
  let η : Measure C := Measure.haar
  let β : Measure B := Measure.haar
  have hc (x : C) : p x.val ∈ B := by
    have h : x.val ∈ Z y := x.property
    rw [goodCoverTwistedCentralizer_eq_comap p y hg] at h
    exact h
  have : η.IsMulRightInvariant := by
    apply isMulRightInvariant_of_central_power (NeZero.ne n) _ η
    intro a b
    exact Subtype.ext (pow_commute_of_commute_projection σ
      (commute_of_mem_glCentralizer_of_isRegularSemisimple hr (hc a) (hc b))).symm.eq
  have : β.IsMulRightInvariant := by
    refine ⟨fun t => ?_⟩
    rw [show (· * t) = (t * ·) from funext fun s => glCentralizer_mul_comm hr s t,
      map_mul_left_eq_self]
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : η.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : β.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν,hν⟩ := compatibleMeasureExists C hC μ η
  have := hν.regular
  let e := kpGoodOrbitEquiv σ D y hg
  have em (x : E) : e (leftQuotientMap C x) = leftQuotientMap B (p x) :=
    rfl
  have hright := hν.right_invariant
  have ht (g : G) : MeasurePreserving (rightTranslate B g) (ν.map e) (ν.map e) := by
    have he : Measurable e := e.continuous.measurable
    have h := hright (sectionMap σ g)
    have heq : (rightTranslate B g : LeftQuotient B → LeftQuotient B) ∘ e =
        e ∘ rightTranslate C (sectionMap σ g) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        change rightTranslate B g (e (leftQuotientMap C x)) = e (leftQuotientMap C (x * sectionMap σ g))
        rw [em, em, map_mul, projection_sectionMap]
        rfl
    have hb := (rightTranslate B g).continuous.measurable
    refine ⟨hb, ?_⟩
    rw [Measure.map_map hb he, heq, ← Measure.map_map he h.measurable, h.map_eq]
  have : (ν.map e).Regular := Measure.Regular.map e
  have hn : ν.map e ≠ 0 := by
    apply Measure.measure_univ_ne_zero.mp
    rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact Measure.measure_univ_ne_zero.mpr hν.nonzero
  obtain ⟨d,_,hd⟩ := exists_pos_smul_eq_of_rightInvariant_quotient B hB β ν₀ (ν.map e) hzero hn hr₀ ht
  have hz := hf y hr hg hne η ν hν
  have he : coverOrbitFunction σ (p y) y hs f ∘ e = twistedOrbitFunction (MonoidHom.id E) y f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f ((sectionMap σ (p x))⁻¹ * y * sectionMap σ (p x)) = f (x⁻¹ * y * x)
      rw [sectionMap_inv_mul_mul_eq_of_projection]
  rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ _ hs, hd, integral_smul_measure,
    show ν.map e = ν.map e.toMeasurableEquiv from rfl, integral_map_equiv]
  change _ • (∫ q, (coverOrbitFunction σ (p y) y hs f ∘ e) q ∂ν) = 0
  rw [he]
  exact (congrArg (fun z : ℂ => (ENNReal.ofReal d).toReal • z) hz).trans (smul_zero _)

end Langlands.KazhdanPatterson
