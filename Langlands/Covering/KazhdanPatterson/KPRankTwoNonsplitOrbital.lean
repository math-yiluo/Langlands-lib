import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitTest
import Langlands.Covering.KazhdanPatterson.KPCoveredRadicalDescent
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Nonsplit
open Filter LocalClassField GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped _root_.Topology commutatorElement
attribute [local instance] trivialCoefficientAction
open HarmonicAnalysis
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {n : ℕ} [NeZero n]
local notation "P" => F × Fˣ
local notation "GL" => GeneralLinear 2 F
local notation "A" => rootsOfUnity n F
open MeasureTheory QuotientIntegration BaseChange TraceFormula
open NormalizedTwoCocycle.Extension (projection_sectionMap)
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
theorem dil_cancel (b : Fˣ) (z : P) : dil b⁻¹ (dil b z) = z := by simp [dil]

omit [NeZero n] in
theorem integrable_orbit {q : F × F} (hq : Good n q)
    (σ : CentralTwoCocycle GL A) (D : LocalSplitData (projection σ)) (δ : σ.Extension)
    (hp : projection σ δ = companion q ^ n)
    (hδ : ∀ c ∈ glCentralizer (companion q), Commute (sectionMap σ c) δ)
    (ν : Measure (Space q)) [ν.Regular] :
    letI := D.topology
    ∀ f : SchwartzBruhat σ.Extension, Integrable (coverOrbitFunction σ (companion q) δ hδ f) ν := by
  let := D.topology
  intro f
  let e := chart q hq.1
  have : T2Space (Space q) := e.isEmbedding.t2Space
  let b := unit (kpRankTwoSlope n q)
  let C := Function.support (f : σ.Extension → ℂ) ∩
    {x | kpRankTwoParameters (projection σ x) = powerParam n q}
  have hc : IsCompact C := (compact_support f).inter_right
    (isClosed_eq (continuous_param.comp D.continuous_projection) continuous_const)
  have hd : ¬ IsSquare (powerParam n q).2 := by
    rw [pow_param n hq.1]
    rintro ⟨a,ha⟩
    apply hq.1
    have hb := hq.2.1
    refine ⟨a / kpRankTwoSlope n q, ?_⟩
    field_simp
    linear_combination ha
  let r (x : σ.Extension) := e.symm (dil b⁻¹ (coord (projection σ x)))
  have hr : ContinuousOn r C := by
    intro x hx
    have h := continuous_coord (upper_ne _ hx.2 hd)
    have hb : Continuous (dil b⁻¹) := by unfold dil; fun_prop
    exact ((e.symm.continuous.comp hb).continuousAt.comp
      (h.comp D.continuous_projection.continuousAt)).continuousWithinAt
  apply (continuous_coverOrbitFunction σ D _ δ hδ f.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.image_of_continuousOn hr)
  intro x hx
  obtain ⟨z,rfl⟩ := e.symm.surjective x
  let y := (sectionMap σ (rep z))⁻¹ * δ * sectionMap σ (rep z)
  have hy : projection σ y = (rep z)⁻¹ * companion q ^ n * rep z := by
    simp only [y,map_mul,map_inv,hp,projection_sectionMap]
  refine ⟨y,⟨hx,?_⟩,?_⟩
  · rw [Set.mem_ofPred_eq,hy,param_conj]; rfl
  · have hg : scaled n q (dil b z) = rep z := by unfold scaled unscale; rw [dil_cancel b]
    have hh := scaled_coord n hq.1 hq.2.1 (dil b z)
    rw [hg] at hh
    unfold r
    rw [hy,hh,dil_cancel]

omit [NeZero n] in
theorem orbital_form {q : F × F} (hq : Good n q)
    (σ : CentralTwoCocycle GL A) (D : LocalSplitData (projection σ)) (δ : σ.Extension)
    (hp : projection σ δ = companion q ^ n)
    (hδ : ∀ c ∈ glCentralizer (companion q), Commute (sectionMap σ c) δ)
    (ν : Measure (Space q)) [ν.Regular]
    (hr : ∀ g, MeasurePreserving (rightTranslate (glCentralizer (companion q)) g) ν ν) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    ∃ L : SchwartzBruhat σ.Extension →ₗ[ℂ] ℂ,
      (∀ f, L f = coverOrbitalIntegral σ (companion q) δ ν f) ∧
      (∀ a h, L (shift a h) = L h) ∧
      (∀ h k : SchwartzBruhat σ.Extension, (∀ y, kpRankTwoParameters (projection σ y) = powerParam n q →
        h y = k y) → L h = L k) := by
  let := D.topology
  have := D.isTopologicalGroup
  let o := coverOrbitFunction σ (companion q) δ hδ
  have hi := integrable_orbit hq σ D δ hp hδ ν
  let L : SchwartzBruhat σ.Extension →ₗ[ℂ] ℂ := {
    toFun f := ∫ x, o f x ∂ν
    map_add' f g := by
      refine Eq.trans ?_ (integral_add (hi f) (hi g))
      apply integral_congr_ae
      filter_upwards with x
      induction x using Quotient.inductionOn with | h x => rfl
    map_smul' c f := by
      refine Eq.trans ?_ (integral_const_mul c (o f))
      apply integral_congr_ae
      filter_upwards with x
      induction x using Quotient.inductionOn with | h x => rfl }
  refine ⟨L,fun f => (coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ δ hδ ν f).symm,?_,?_⟩
  · intro a h
    refine Eq.trans ?_ ((hr (projection σ a)).integral_comp
      (rightTranslate _ _).toMeasurableEquiv.measurableEmbedding (o h))
    apply integral_congr_ae
    filter_upwards with x
    induction x using Quotient.inductionOn with
    | h g =>
      change shift a h ((sectionMap σ g)⁻¹ * δ * sectionMap σ g) =
        h ((sectionMap σ (g * projection σ a))⁻¹ * δ * sectionMap σ (g * projection σ a))
      have he : projection σ (sectionMap σ g * a) = g * projection σ a := by simp
      rw [shift_apply,← he,sectionMap_inv_mul_mul_eq_of_projection]
      group
  · intro h k he
    apply integral_congr_ae
    filter_upwards with x
    induction x using Quotient.inductionOn with
    | h g =>
      apply he ((sectionMap σ g)⁻¹ * δ * sectionMap σ g)
      rw [map_mul,map_mul,map_inv,projection_sectionMap,hp,param_conj]
      rfl

def weight (n : ℕ) (q : F × F) : ℂ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (q.1^2-q.2) /
    LocalField.residueNormalizedAbsoluteValue F (q.1^2-q.2) ^ n)

open scoped WithZeroTopology in
omit [CharZero F] in
theorem weight_constant (n : ℕ) {p : F × F} (hd : ¬ IsSquare p.2) :
    ∀ᶠ q in 𝓝 p, weight n q = weight n p := by
  let v := ValuativeRel.valuation F
  have hv : Continuous (fun q : F × F => v (q.1^2-q.2)) :=
    IsValuativeTopology.continuous_valuation.comp ((continuous_fst.pow 2).sub continuous_snd)
  have h0 := nonsq_det hd
  have hv₀ := v.ne_zero_iff.mpr h0
  filter_upwards [(hv.tendsto p).eventually
    (WithZeroTopology.singleton_mem_nhds_of_ne_zero hv₀)] with q hq
  have he : v (q.1^2-q.2) = v (p.1^2-p.2) := hq
  have hval : FML.normalizedMultiplicativeValuation F (q.1^2-q.2) =
      FML.normalizedMultiplicativeValuation F (p.1^2-p.2) :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) he
  have hne := v.ne_zero_iff.mp (he.symm ▸ hv₀ : v (q.1^2-q.2) ≠ 0)
  unfold weight
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F hne,
    LocalField.residueNormalizedAbsoluteValue_of_ne_zero F h0,hval]

theorem weyl_weight (n : ℕ) {q : F × F} (hd : ¬ IsSquare q.2) :
    (kpWeylDiscriminantFactor (companion q ^ n) : ℂ) =
      (LocalField.residueNormalizedAbsoluteValue F (kpRankTwoSlope n q) : ℂ) *
        weight n q * kpWeylDiscriminantFactor (companion q) := by
  rw [kpRankTwoSlopeWeyl _ n (param_companion (nonsq_det hd)), mul_div_assoc,
    map_mul, map_div₀, map_pow, map_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (AbsoluteValue.nonneg _ _), Complex.ofReal_mul, Complex.ofReal_mul]
  rfl

omit [CharZero F] [NeZero n] in
theorem star_commutes (K : CentralTwoCocycle GL A) (H : Fˣ →* Fˣ →* A) (hn : (n : F) ≠ 0)
    (q : F × F) (c : GL) (hc : c ∈ glCentralizer (companion q)) :
    Commute (sectionMap (K.pointwiseMul (determinantTwist H 0)) c)
      (kpTwistedStarMap hn K H 0 (companion q)) := by
  rw [glCentralizer_eq_centralizer,Subgroup.mem_centralizer_singleton_iff] at hc
  apply commute_kpTwistedStarMap_of_commute_projection
  rw [projection_sectionMap]
  exact hc

omit [NeZero n] in
theorem match_upper (K : CentralTwoCocycle GL A) (H : Fˣ →* Fˣ →* A) (hn : (n : F) ≠ 0)
    {q : F × F} (hq : Good n q) (g : SchwartzBruhat P) (f : GL → ℂ)
    (ft : (K.pointwiseMul (determinantTwist H 0)).Extension → ℂ)
    (hf : ∀ x : GL, kpRankTwoParameters x = q → f x = weight n q * g (coord x))
    (ht : ∀ z, ft (starOrbit K H hn q z) = g z) :
    KPHeckeIntegralIdentity (K.pointwiseMul (determinantTwist H 0)) f ft (companion q)
      (kpTwistedStarMap hn K H 0 (companion q)) := by
  intro ν hν hr
  let e := chart q hq.1
  let b := unit (kpRankTwoSlope n q)
  have hl : orbitalIntegral (companion q) ν f = weight n q * ∫ a, g (e a) ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    have he := hf _ (orbit_param hq.1 a)
    induction a using Quotient.inductionOn with | h a => exact he
  let G := K.pointwiseMul (determinantTwist H 0)
  have ht' : coverOrbitalIntegral G (companion q) (kpTwistedStarMap hn K H 0 (companion q)) ν ft =
      ∫ a, g (dil b (e a)) ∂ν := by
    rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction G _ _ (star_commutes K H hn q)]
    apply integral_congr_ae
    filter_upwards with a
    obtain ⟨z,rfl⟩ := e.symm.surjective a
    rw [e.apply_symm_apply,← ht]
    have he : scaled n q (dil b z) = rep z := by unfold scaled unscale; rw [dil_cancel b]
    unfold starOrbit liftScaled
    rw [he]
    rfl
  have hs := chart_scale hq.1 ν hr b g g.continuous g.hasCompactSupport
  rw [ht',hl,weyl_weight n hq.1,← hs,show (b : F) = kpRankTwoSlope n q from unit_val hq.2.1]
  unfold e
  ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem good_of_regular {q : F × F} (hd : ¬ IsSquare q.2) {x : GL} (hx : kpRankTwoParameters x = q)
    (hr : JacquetLanglands.IsRegularSemisimple (x ^ n)) : Good n q := by
  have hw := det_ordinaryWeylDifferential _ hr
  have hn : weylDiscriminant (x ^ n) ≠ 0 := hw.2 ▸ hw.1.ne_zero
  refine ⟨hd,fun h => hn (by rw [RankTwoPower.weyl_eq x n hx,h]; simp),?_⟩
  have he := orbit_coord x hx (nonsq_det hd) (upper_ne x hx hd)
  have hp : (rep (coord x))⁻¹ * companion q ^ n * rep (coord x) = x ^ n := by
    simpa only [MulAut.conj_apply,inv_inv,he] using
      map_pow (MulAut.conj (rep (coord x))⁻¹) (companion q) n
  exact (isRegularSemisimple_conj_iff _ _).mp (hp.symm ▸ hr)

end Langlands.KazhdanPatterson.Nonsplit
