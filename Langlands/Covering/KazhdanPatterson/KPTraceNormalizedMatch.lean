import Langlands.Covering.KazhdanPatterson.KPTracePowerPartMatch
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCut
import Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair

/-! # Central matching for the coefficient-normalized Haar measure -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson.KPTracePlace
open _root_.MeasureTheory GeneralLinear JacquetLanglands HarmonicAnalysis BaseChange
open QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection inl projection_inl sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
open scoped Classical

private theorem integral_average {X I : Type} [MeasurableSpace X] [Fintype I] [Nonempty I]
    (δ : Measure X) (a L : ℂ) (hne : L ≠ 0) (f : I → X → ℂ) (g : X → ℂ)
    (hf : ∀ i, a * (∫ x, f i x ∂δ) = L)
    (he : ∀ x, ∑ i, f i x = (Fintype.card I : ℂ) * g x) :
    a * (∫ x, g x ∂δ) = L := by
  have hi (i : I) (_ : i ∈ Finset.univ) : Integrable (f i) δ := by
    by_contra h
    apply hne
    rw [← hf i, integral_undef h, mul_zero]
  have h := congrArg (fun b : I → ℂ => ∑ i, b i) (funext hf)
  rw [← Finset.mul_sum, ← integral_finsetSum _ hi, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  simp only [he, integral_const_mul] at h
  rw [mul_left_comm] at h
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) h

variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
set_option quotPrecheck false
local notation "Z" => Subgroup.center p.E
local notation "S" => kpTwistedStarMap p.hn p.K p.H c
local notation "P" => (determinantPowerPreimage p.G n : Set p.E)

private def Fits (ω : p.Fˣ →* ℂˣ) (η : Z →* ℂˣ) : Prop :=
  (∀ a, η ⟨inl p.G a,p.G.inl_mem_center a⟩ = p.ε.val a) ∧
  (∀ (z : p.Fˣ) (h : scalarPowerLift p.G n z ∈ Z), η ⟨_,h⟩ = ω z)

private def centralTwist (η : Z →* ℂˣ) (χ : p.PowerDual) : Z →* ℂˣ :=
  η * (χ.comp p.detClass).comp (Z).subtype

theorem detClass_scalarPower (z : p.Fˣ) : p.detClass (scalarPowerLift p.G n z) = 1 := by
  rw [p.detClass_eq_one]
  change projection p.G (scalarPowerLift p.G n z) ∈ determinantPowerSubgroup n (r+1) p.F
  rw [projection_scalarPowerLift, map_pow, mem_determinantPowerSubgroup]
  exact ⟨_,(map_pow _ _ _).symm⟩

private theorem fits_twist {ω : p.Fˣ →* ℂˣ} {η : Z →* ℂˣ} (h : p.Fits ω η)
    (χ : p.PowerDual) : p.Fits ω (p.centralTwist η χ) := by
  constructor
  · intro a
    change η _ * χ (p.detClass (inl p.G a)) = _
    have he : p.detClass (inl p.G a) = 1 := by
      rw [detClass, MonoidHom.comp_apply, MonoidHom.comp_apply, projection_inl, map_one, map_one]
    rw [he,map_one,mul_one,h.1]
  · intro z hz
    change η _ * χ (p.detClass (scalarPowerLift p.G n z)) = _
    rw [p.detClass_scalarPower,map_one,mul_one,h.2]

private theorem center_integrable (ν : Measure Z) [ν.IsHaarMeasure]
    {ω : p.Fˣ →* ℂˣ} (hω : IsOpen (ω.ker : Set p.Fˣ)) {η : Z →* ℂˣ} (h : p.Fits ω η)
    (f : SchwartzBruhat p.E) (y : p.E) :
    Integrable (fun z : Z => f (z.val * y) * (η z : ℂ)) ν := by
  have ho := isOpen_ker_of_scalarPowerLift_compatibility p.G
    (fun a : rootsOfUnity n p.F => show a ^ n = 1 from Subtype.ext a.property)
    (ωt := η) (fun z => h.2 z _) p.D (Nat.succ_pos r) p.hn hω
  have hc := continuous_of_isOpen_ker_units η ho
  have hZ : IsClosed (Z : Set p.E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have he : Topology.IsClosedEmbedding (fun z : Z => z.val * y) :=
    (Homeomorph.mulRight y).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal
  exact ((f.continuous.comp (continuous_subtype_val.mul continuous_const)).mul
    (Units.continuous_val.comp hc)).integrable_of_hasCompactSupport
      ((f.hasCompactSupport.comp_isClosedEmbedding he).mul_right (f' := fun z => (η z : ℂ)))

private theorem sum_twist (ν : Measure Z) [ν.IsHaarMeasure]
    {ω : p.Fˣ →* ℂˣ} (hω : IsOpen (ω.ker : Set p.Fˣ)) {η : Z →* ℂˣ} (h : p.Fits ω η)
    (f : SchwartzBruhat p.E) (y : p.E) (hy : y ∈ P) :
    ∑ χ : p.PowerDual, centerAverage ν (p.centralTwist η χ) f y =
      (Fintype.card p.PowerDual : ℂ) * centerAverage ν η (p.powerPart f) y := by
  have hc : Fintype.card p.PowerDual = Fintype.card p.PowerClasses := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Clifford.card_characters_eq (A := p.PowerClasses)
  unfold centerAverage
  rw [← integral_finsetSum _ (fun χ _ => p.center_integrable ν hω (p.fits_twist h χ) f y),
    ← integral_const_mul, hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have he : p.detClass (z.val * y) = p.detClass z.val := by
    rw [map_mul,(p.detClass_eq_one _).mpr hy]
    exact mul_one (p.detClass z.val)
  simp only [centralTwist, MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
    Units.val_mul, ← Finset.mul_sum]
  rw [← he, Clifford.sum_characters_apply (A := p.PowerClasses), powerPart_apply]
  by_cases hz : z.val * y ∈ P
  · rw [ite_eq_left ((p.detClass_eq_one _).mpr hz), Set.indicator_of_mem hz]
    ring
  rw [ite_eq_right (mt (p.detClass_eq_one _).mp hz), Set.indicator_of_notMem hz,
    mul_zero,mul_zero,zero_mul,mul_zero]

private def coverValue (ν : Measure Z) (η : Z →* ℂˣ) (f : SchwartzBruhat p.E) (t : p.Lin)
    (δ : Measure (LeftQuotient (glCentralizer t))) : ℂ :=
  (kpWeylDiscriminantFactor (t ^ n) : ℂ) *
    coverOrbitalIntegral p.G t (S t) δ (centerAverage ν η f)

private theorem coverValue_scale (ν₀ ν : Measure Z) [ν₀.IsHaarMeasure] [ν.IsHaarMeasure]
    (η : Z →* ℂˣ) (f : SchwartzBruhat p.E) (t : p.Lin)
    (δ : Measure (LeftQuotient (glCentralizer t))) :
    p.coverValue ν η f t δ = (Measure.haarScalarFactor ν ν₀ : ℂ) * p.coverValue ν₀ η f t δ := by
  have : SecondCountableTopology p.E := localSplit_secondCountableTopology p.G p.D
  have : SecondCountableTopology Z := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hz : IsClosed (Z : Set p.E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  have he (y : p.E) : centerAverage ν η f y =
      (Measure.haarScalarFactor ν ν₀ : ℂ) * centerAverage ν₀ η f y := by
    unfold centerAverage
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul ν ν₀, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul]
  simp only [coverValue,coverOrbitalIntegral,he,integral_const_mul]
  exact mul_left_comm _ _ _

private theorem powerPart_of_matches (ν : Measure Z) [ν.IsHaarMeasure] {x : p.Test}
    (hx : p.MatchesWith ν x) {ω : p.Fˣ →* ℂˣ} (hω : IsOpen (ω.ker : Set p.Fˣ))
    {η : Z →* ℂˣ} (h : p.Fits ω η) (t : p.Lin) (ht : IsRegularSemisimple (t ^ n))
    (δ : Measure (LeftQuotient (glCentralizer t))) (hr : δ.Regular)
    (hv : ∀ g, MeasurePreserving (rightTranslate (glCentralizer t) g) δ δ)
    (hne : p.coverValue ν η x.2 t δ ≠ 0) :
    p.coverValue ν η (p.powerPart x.2) t δ = p.coverValue ν η x.2 t δ := by
  let u : LeftQuotient (glCentralizer t) → p.E := fun q => sectionMap p.G (Quotient.out q)
  let y := fun q => (u q)⁻¹ * S t * u q
  refine integral_average δ (kpWeylDiscriminantFactor (t ^ n) : ℂ) _ hne
    (fun χ q => centerAverage ν (p.centralTwist η χ) x.2 (y q))
    (fun q => centerAverage ν η (p.powerPart x.2) (y q)) ?_ ?_
  · intro χ
    have hχ := p.fits_twist h χ
    exact (hx ω hω _ hχ.1 hχ.2 t ht δ hr hv).trans (hx ω hω _ h.1 h.2 t ht δ hr hv).symm
  · exact fun q => p.sum_twist ν hω h x.2 _ (p.star_conj_mem t (u q))

/-- At a fixed regular power the restricted test agrees on the full central orbit
with a regular star test. -/
private theorem exists_star_at (f : SchwartzBruhat p.E) (t : p.Lin)
    (ht : IsRegularSemisimple (t ^ n)) :
    ∃ x : p.Star, p.powerPart x.val.2 = x.val.2 ∧
      ∀ (ν : Measure Z) (η : Z →* ℂˣ) (δ : Measure (LeftQuotient (glCentralizer t))),
        p.coverValue ν η x.val.2 t δ = p.coverValue ν η (p.powerPart f) t δ := by
  have := LocalFieldTopology.totallyDisconnectedSpace p.F
  have hd := det_ordinaryWeylDifferential (t ^ n) ht
  have hd0 : weylDiscriminant (t ^ n) ≠ 0 := hd.2 ▸ hd.1.ne_zero
  obtain ⟨B,hB,hTB,hB0⟩ := SchwartzBruhat.exists_isClopen_between
    (isCompact_singleton (x := weylDiscriminant (t ^ n)))
    (isClosed_singleton (x := (0 : p.F))).isOpen_compl (Set.singleton_subset_iff.mpr hd0)
  let U := (weylDiscriminant ∘ projection p.G) ⁻¹' B
  have hU : IsClopen U := hB.preimage (continuous_weylDiscriminant.comp p.D.continuous_projection)
  let g := cutOff (p.powerPart f) hU.isOpen hU.isClosed.isOpen_compl disjoint_compl_right (by simp)
  have hg (y : p.E) : g y = U.indicator (p.powerPart f) y := rfl
  have hs (y : p.E) (hy : g y ≠ 0) : y ∈ determinantPowerPreimage p.G n ∧
      IsRegularSemisimple (projection p.G y) := by
    have hu : y ∈ U := by
      by_contra hn
      exact hy (by rw [hg,Set.indicator_of_notMem hn])
    refine ⟨?_,kpRegular_of_discriminant (hB0 hu)⟩
    by_contra hn
    exact hy (by rw [hg,Set.indicator_of_mem hu,powerPart_apply,Set.indicator_of_notMem hn])
  obtain ⟨l,hl,_⟩ := (kpRegularStarPullbackTest (Nat.succ_pos r) p.hn p.hζ p.K p.H c p.hH
    p.diagonal p.D p.μZ).choose_spec.2 p.ε g hs
  refine ⟨⟨(l,g),hs,hl⟩,?_,?_⟩
  · change p.powerPart g = g
    ext y
    rw [powerPart_apply]
    by_cases hy : g y = 0
    · by_cases h : y ∈ P
      · exact Set.indicator_of_mem h _
      rw [Set.indicator_of_notMem h,hy]
    exact Set.indicator_of_mem (hs y hy).1 _
  · intro ν η δ
    unfold coverValue coverOrbitalIntegral
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    let u := sectionMap p.G (Quotient.out q)
    unfold centerAverage
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hu : z.val * (u⁻¹ * S t * u) ∈ U := by
      change weylDiscriminant (projection p.G (z.val * (u⁻¹ * S t * u))) ∈ B
      have hj := weylDiscriminant_conj (projection p.G u)⁻¹ (t ^ n)
      rw [inv_inv] at hj
      rw [map_mul,map_mul,map_mul,map_inv,projection_kpTwistedStarMap,
        ← scalar_kpCenterScalarProjection p.G (Nat.succ_pos r) z,weylDiscriminant_scalar_mul,hj]
      exact hTB (Set.mem_singleton _)
    exact congrArg (· * (η z : ℂ)) ((hg _).trans (Set.indicator_of_mem hu _))

private theorem transfer_matching (ν₀ ν : Measure Z) [ν₀.IsHaarMeasure] [ν.IsHaarMeasure]
    (hν : p.CoefficientMeasure p.μZ ν) (x : p.Test) (hx : p.MatchesWith ν₀ x)
    (ha : ν₀ = p.νZ ∨ p.OrbitalPair x) : p.MatchesWith ν x := by
  intro ω hω η hε hη t ht δ hr hv
  have hm := hx ω hω η hε hη t ht δ hr hv
  refine Eq.trans ?_ hm
  change p.coverValue ν η x.2 t δ = p.coverValue ν₀ η x.2 t δ
  rw [p.coverValue_scale ν₀ ν]
  by_cases hz : p.coverValue ν₀ η x.2 t δ = 0
  · rw [hz,mul_zero]
  have hp := p.powerPart_of_matches ν₀ hx hω (η := η) ⟨hε,hη⟩ t ht δ hr hv hz
  rw [← hp,← p.coverValue_scale]
  rcases ha with rfl | ho
  · obtain ⟨y,hy,he⟩ := p.exists_star_at x.2 t ht
    rw [← he ν, ← he p.νZ]
    have h := powerPartMatch p ν hν y.val (p.star_orbitalPair y)
    rw [hy] at h
    exact (h ω hω η hε hη t ht δ hr hv).trans (p.matches_star y ω hω η hε hη t ht δ hr hv).symm
  · rw [hp]
    exact (powerPartMatch p ν hν x ho ω hω η hε hη t ht δ hr hv).trans hm.symm

/-- Either kind of finite test used in the trace comparison matches with the
same coefficient-normalized central measure. -/
def NormalizedMatchStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
    (ν : Measure (Subgroup.center p.E)) [ν.IsHaarMeasure], p.CoefficientMeasure p.μZ ν →
      ∀ x : p.Test, p.Matches x ∨ p.IntegralPair x → p.MatchesWith ν x

theorem normalizedMatch : NormalizedMatchStatement := by
  intro r n _ c p ν _ hν x hx
  rcases hx with hm | hi
  · exact p.transfer_matching p.νZ ν hν x hm (Or.inl rfl)
  obtain ⟨_,_,_,_,ho,ha,_⟩ := hi
  obtain ⟨ν₀,h₀,hm⟩ := ha p.μZ
  exact p.transfer_matching ν₀ ν hν x hm (Or.inr ho)

end Langlands.KazhdanPatterson.KPTracePlace
