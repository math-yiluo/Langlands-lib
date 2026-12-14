import Langlands.Covering.KazhdanPatterson.KPTraceEllipticCut
import Langlands.Covering.KazhdanPatterson.KPGeometricDensity
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement

/-! # Genuine character traces under elliptic restriction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula HarmonicAnalysis
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap inl projection_inl)
open HarmonicAnalysis.Distribution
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

/-- At a good element, vanishing on the downstairs quotient also gives vanishing on the
covering quotient, including after any coefficient translation of the test. -/
theorem HasVanishingNonEllipticCoverOrbitalIntegrals.coefficientTranslate
    [MeasurableSpace G] {f : E → ℂ} (hf : HasVanishingNonEllipticCoverOrbitalIntegrals σ f)
    (y : E) (hr : IsRegularSemisimple (p y)) (hne : ¬ IsRegularElliptic (p y))
    (hg : IsGoodCoverElement p y) (a : rootsOfUnity n F) :
    letI := D.topology
    ∀ (ν : Measure (LeftQuotient (Z y))), ν.Regular →
      (∀ g, MeasurePreserving (rightTranslate (Z y) g) ν ν) →
      orbitalIntegral y ν (fun g => f (inl σ a * g)) = 0 := by
  let := D.topology
  let := D.isTopologicalGroup
  intro ν hν hright
  let C := Z y
  let B := glCentralizer (p y)
  let e : LeftQuotient C ≃ₜ LeftQuotient B :=
    leftQuotientHomeomorphOfOpenHom p C B (goodCoverTwistedCentralizer_eq_comap p y hg)
      D.continuous_projection D.isOpenMap_projection (fun g => ⟨sectionMap σ g, by simp⟩)
  have em (x : E) : e (leftQuotientMap C x) = leftQuotientMap B (p x) :=
    leftQuotientHomeomorphOfOpenHom_mk ..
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
  have hz : coverOrbitalIntegral σ (p y) (inl σ a * y) (ν.map e) f = 0 := by
    have he : p y = p (inl σ a * y) := by rw [map_mul, projection_inl, one_mul]
    let hB := congrArg (glCentralizer (n := r) (F := F)) he
    rw [← coverOrbitalIntegral_transport σ hB]
    refine hf _ (he ▸ hr) (he ▸ hne) ?_ _ (transportOrbitalMeasure_regular hB (Measure.Regular.map e))
      (transportOrbitalMeasure_right hB ht)
    intro b hb
    apply Commute.mul_right (Subgroup.mem_center_iff.mp (σ.inl_mem_center a) _)
    apply hg
    rw [projection_sectionMap]
    rw [← he, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hb
    exact hb
  let φ := twistedOrbitFunction (MonoidHom.id E) y (fun g => f (inl σ a * g))
  have hφ (q : LeftQuotient B) :
      f ((sectionMap σ (Quotient.out q))⁻¹ * (inl σ a * y) * sectionMap σ (Quotient.out q)) = φ (e.symm q) := by
    let x := sectionMap σ (Quotient.out q)
    have he : e.symm q = leftQuotientMap C x := by
      apply e.injective
      rw [e.apply_symm_apply, em, projection_sectionMap]
      exact (Quotient.out_eq q).symm
    rw [he]
    change f (x⁻¹ * (inl σ a * y) * x) = f (inl σ a * (x⁻¹ * y * x))
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (σ.inl_mem_center a), mul_assoc, mul_assoc]
    simp only [mul_assoc]
  unfold coverOrbitalIntegral at hz
  rw [show ν.map e = ν.map e.toMeasurableEquiv from rfl, integral_map_equiv] at hz
  change (∫ q, φ q ∂ν) = 0
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) hz
  rw [hφ]
  exact congrArg φ (e.symm_apply_apply q).symm

open scoped Classical

/-- Genuine admissible characters do not see the nonelliptic part of a regular test
whose good nonelliptic orbital integrals vanish. -/
theorem kpTrace_cover_character_ellipticCut [CharZero F] [NeZero n] [MeasurableSpace G]
    (hr : 0 < r) (hn : (n : F) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace E := borel _
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure E) [μ.IsHaarMeasure] (f : SchwartzBruhat E)
      (hf : ∀ g, ¬ IsRegularSemisimple (p g) → f g = 0),
      HasVanishingNonEllipticCoverOrbitalIntegrals σ f →
      ∀ (W : Type*) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ E W) (hπ : IsAdmissible π),
        (∀ a x, π (inl σ a) x = (ε.val a : ℂ) • x) →
        Character.distribution μ π hπ (kpTraceEllipticCut p D.continuous_projection f hf) =
          Character.distribution μ π hπ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ f hf hv W _ _ π hπ hgen
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  let g := f - kpTraceEllipticCut p D.continuous_projection f hf
  have hz : KPGoodRegularOrbitalVanishing p μ (antiGenuineProjection (inl σ) ε.val g) := by
    intro y hy hg C μC _ _ ν hν
    let : MeasurableSpace (LeftQuotient C) := borel _
    let : BorelSpace (LeftQuotient C) := ⟨rfl⟩
    have : ν.Regular := hν.regular
    let T := kpGoodRegularOrbitalDistribution σ D y hy hg ν
    have ht (a : rootsOfUnity n F) :
        T (Hecke.TestFunction.pullback (Homeomorph.mulLeft (inl σ a)) g) = 0 := by
      let k := fun x => f (inl σ a * x)
      let b : ℂ := if IsRegularElliptic (p y) then 0 else 1
      have he : twistedOrbitFunction (MonoidHom.id E) y (fun x => g (inl σ a * x)) =
          fun q => b * twistedOrbitFunction (MonoidHom.id E) y k q := by
        funext q
        induction q using Quotient.inductionOn with
        | h x =>
          let z := inl σ a * (x⁻¹ * y * x)
          change f z - kpTraceEllipticCut p D.continuous_projection f hf z = b * f z
          have hz : IsRegularElliptic (p z) ↔ IsRegularElliptic (p y) := by
            simp only [z, map_mul, projection_inl, one_mul, map_inv, BaseChange.isRegularElliptic_conj_iff]
          rw [kpTraceEllipticCut_apply, hz]
          by_cases h : IsRegularElliptic (p y) <;> simp only [h, b, ite_true, ite_false, sub_self, sub_zero, one_mul, zero_mul]
      change (∫ q, twistedOrbitFunction (MonoidHom.id E) y (fun x => g (inl σ a * x)) q ∂ν) = 0
      rw [he, integral_const_mul]
      by_cases hel : IsRegularElliptic (p y)
      · simp only [b, ite_eq_left hel, zero_mul]
      · exact mul_eq_zero_of_right _ (hv.coefficientTranslate σ D y hy hel hg a ν hν.regular hν.right_invariant)
    change T (antiGenuineProjection (inl σ) ε.val g) = 0
    simp only [antiGenuineProjection, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      _root_.map_sum, LinearEquiv.coe_coe, ht, smul_zero, Finset.sum_const_zero]
  have hm := (kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing σ D ε hr hn μ _
    (isAntiGenuine_antiGenuineProjection (inl σ) ε.val g)).mpr hz
  have h := kpCharacter_eq_zero_of_mem_conjugationDifferenceSpan σ D hn μ _ _ hm W π hπ
  rw [distribution_antiGenuineProjection μ π hπ _ _ hgen] at h
  unfold g at h
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

end Langlands.KazhdanPatterson
