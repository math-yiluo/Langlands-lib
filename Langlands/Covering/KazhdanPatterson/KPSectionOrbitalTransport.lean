import Langlands.Covering.KazhdanPatterson.KPSectionOrbitalDensity
import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPLiftRingEquiv
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.ConcordanceRingEquiv

/-! # Changing local fields in star orbital matching -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure
open QuotientIntegration BaseChange JacquetLanglands
open TraceFormula (orbitalIntegral twistedOrbitFunction)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "G'" => GeneralLinear r E

/-- The homeomorphism between the ordinary orbit spaces induced by a group isomorphism. -/
def kpSectionOrbitEquiv (a : G ≃ₜ* G') (x : G) :
    LeftQuotient (glCentralizer x) ≃ₜ LeftQuotient (glCentralizer (a x)) :=
  cosetHomeomorph a (map_mem_twistedCentralizer_iff a (MonoidHom.id G) (MonoidHom.id G')
    (fun _ => rfl) x)

private theorem pull_orbital_measure (a : G ≃ₜ* G') (x : G)
    (ν' : Measure (LeftQuotient (glCentralizer (a x)))) (hν' : ν'.Regular)
    (hi : ∀ g, MeasurePreserving (rightTranslate (glCentralizer (a x)) g) ν' ν') :
    ∃ ν : Measure (LeftQuotient (glCentralizer x)), ν.Regular ∧
      (∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) ∧
      (ν' ≠ 0 → ν ≠ 0) ∧ ∀ f : G' → ℂ, orbitalIntegral (a x) ν' f = orbitalIntegral x ν (f ∘ a) := by
  let hc := map_mem_twistedCentralizer_iff a (MonoidHom.id G) (MonoidHom.id G') (fun _ => rfl) x
  let b := kpSectionOrbitEquiv a x
  refine ⟨ν'.map b.symm, Measure.Regular.map b.symm, ?_,
    (Measure.map_ne_zero_iff b.symm.continuous.measurable.aemeasurable).2, ?_⟩
  · intro g
    refine ⟨(rightTranslate _ g).continuous.measurable, ?_⟩
    have he : rightTranslate (glCentralizer x) g ∘ b.symm =
        b.symm ∘ rightTranslate (glCentralizer (a x)) (a g) := by
      ext q
      apply b.injective
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
      exact (rightTranslate_cosetHomeomorph a hc g (b.symm q)).symm.trans
        (congrArg (rightTranslate _ (a g)) (b.apply_symm_apply q))
    rw [Measure.map_map (rightTranslate _ _).continuous.measurable b.symm.continuous.measurable,
      he, ← Measure.map_map b.symm.continuous.measurable (rightTranslate _ _).continuous.measurable,
      (hi (a g)).map_eq]
  · intro f
    have hm : (ν'.map b.symm).map b = ν' := by
      rw [Measure.map_map b.continuous.measurable b.symm.continuous.measurable,
        Homeomorph.self_comp_symm, Measure.map_id]
    exact (congrArg (fun μ => orbitalIntegral (a x) μ f) hm.symm).trans
      (twistedOrbitalIntegral_map_equiv a (MonoidHom.id G) (MonoidHom.id G') (fun _ => rfl)
        x (ν'.map b.symm) f)

variable (hn : (n : F) ≠ 0) (hn' : (n : E) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (κ' : CentralTwoCocycle (GeneralLinear r E) (rootsOfUnity n E))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (H' : Eˣ →* Eˣ →* rootsOfUnity n E) (c : ℤ)
local notation "τ" => κ.pointwiseMul (determinantTwist H c)
local notation "τ'" => κ'.pointwiseMul (determinantTwist H' c)
local notation "S" => kpTwistedStarMap hn κ H c
local notation "S'" => kpTwistedStarMap hn' κ' H' c

/-- An integral on a star orbit equals the ordinary orbital integral of the pullback. -/
theorem coverOrbitalIntegral_kpTwistedStarMap (x : G)
    (ν : Measure (LeftQuotient (glCentralizer x))) (ft : (τ).Extension → ℂ) :
    coverOrbitalIntegral (τ) x ((S) x) ν ft = orbitalIntegral x ν (ft ∘ (S)) := by
  symm
  apply integral_congr_ae
  filter_upwards with q
  refine (congrArg (twistedOrbitFunction (MonoidHom.id G) x (ft ∘ (S)))
    (Quotient.out_eq q).symm).trans ?_
  change ft ((S) (q.out⁻¹ * x * q.out)) = _
  rw [kpTwistedStarMap_conj]

variable (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
local notation "A" => BaseChange.generalLinearRingEquiv (n := r) e he he'
variable {f : GeneralLinear r F → ℂ} {ft : (κ.pointwiseMul (determinantTwist H c)).Extension → ℂ}
  {f' : GeneralLinear r E → ℂ} {ft' : (κ'.pointwiseMul (determinantTwist H' c)).Extension → ℂ}
  (hf : ∀ g, f' (BaseChange.generalLinearRingEquiv e he he' g) = f g)
  (hft : ∀ g, ft' (kpTwistedStarMap hn' κ' H' c (BaseChange.generalLinearRingEquiv e he he' g)) =
    ft (kpTwistedStarMap hn κ H c g))

include hf hft

private theorem star_match_iff (x : G) (ν : Measure (LeftQuotient (glCentralizer x)))
    (ν' : Measure (LeftQuotient (glCentralizer ((A) x))))
    (ho : ∀ g : G' → ℂ, orbitalIntegral ((A) x) ν' g = orbitalIntegral x ν (g ∘ (A))) :
    ((kpWeylDiscriminantFactor (((A) x) ^ n) : ℂ) *
        coverOrbitalIntegral (τ') ((A) x) ((S') ((A) x)) ν' ft' =
      (kpWeylDiscriminantFactor ((A) x) : ℂ) * orbitalIntegral ((A) x) ν' f') ↔
    ((kpWeylDiscriminantFactor (x ^ n) : ℂ) * coverOrbitalIntegral (τ) x ((S) x) ν ft =
      (kpWeylDiscriminantFactor x : ℂ) * orbitalIntegral x ν f) := by
  have hw (g : G) : kpWeylDiscriminantFactor ((A) g) = kpWeylDiscriminantFactor g :=
    kpWeylDiscriminantFactor_ringEquiv e he he' g
  rw [← map_pow, hw, hw, coverOrbitalIntegral_kpTwistedStarMap,
    coverOrbitalIntegral_kpTwistedStarMap, ho, ho, show f' ∘ (A) = f from funext hf,
    show (ft' ∘ (S')) ∘ (A) = ft ∘ (S) from funext hft]

/-- A single nonzero matching measure pulls back through a field isomorphism. -/
theorem hasKPSectionMatchedMeasure_pullback (x : G)
    (h : HasKPSectionMatchedMeasure (τ') f' ft' ((A) x) ((S') ((A) x))) :
    HasKPSectionMatchedMeasure (τ) f ft x ((S) x) := by
  obtain ⟨ν', hnz, hν', hi', hm⟩ := h
  obtain ⟨ν, hν, hi, hnz', ho⟩ := pull_orbital_measure (A) x ν' hν' hi'
  exact ⟨ν, hnz' hnz, hν, hi, (star_match_iff hn hn' κ κ' H H' c e he he' hf hft x ν ν' ho).mp hm⟩

/-- Matching at every regular power passes to transported tests. Only the
values of the cover tests at stars have to correspond. -/
theorem kpStarOrbitalMatch_transport (h : KPStarOrbitalMatch hn κ H c f ft) :
    KPStarOrbitalMatch hn' κ' H' c f' ft' := by
  intro y hy
  obtain ⟨x, rfl⟩ := (A).surjective y
  rw [← map_pow, generalLinearRingEquiv_isRegularSemisimple_iff] at hy
  intro ν' hν' hi'
  obtain ⟨ν, hν, hi, _, ho⟩ := pull_orbital_measure (A) x ν' hν' hi'
  exact (star_match_iff hn hn' κ κ' H H' c e he he' hf hft x ν ν' ho).mpr (h x hy ν hν hi)

end Langlands.KazhdanPatterson
