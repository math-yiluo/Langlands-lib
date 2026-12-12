import Langlands.BaseChange.Unitary.SimilitudeChartTorusHaar

/-! # Chart Satake transforms as product Satake transforms

See `SimilitudeChartSatakeIntegral.md`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology TopologicalSpace Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

section CosetSum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The quotient of a second countable topological group by an open subgroup is countable. -/
theorem countable_quotient_of_isOpen [SecondCountableTopology G] {U : Subgroup G}
    (hU : IsOpen (U : Set G)) : Countable (G ⧸ U) := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  have : SeparableSpace (G ⧸ U) :=
    QuotientGroup.mk_surjective.denseRange.separableSpace QuotientGroup.continuous_mk
  exact separableSpace_iff_countable.mp this

/-- The integral of a function constant on the left cosets of an open subgroup of volume one,
for a left invariant measure, is the sum of its values on the cosets. -/
theorem integral_eq_tsum_of_quotient (μ : Measure G) [μ.IsMulLeftInvariant]
    {U : Subgroup G} (hU : IsOpen (U : Set G)) (hμ : μ U = 1) [Countable (G ⧸ U)]
    {g : G → ℂ} {ĝ : G ⧸ U → ℂ} (hĝ : ∀ x : G, ĝ (QuotientGroup.mk x) = g x) :
    ∫ x, g x ∂μ = ∑' q, ĝ q := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  let s : G ⧸ U → Set G := fun q => QuotientGroup.mk ⁻¹' {q}
  have hm (q : G ⧸ U) : MeasurableSet (s q) :=
    ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet
  have hd : Pairwise (Function.onFun Disjoint s) := fun q q' h =>
    (Set.disjoint_singleton.mpr h).preimage _
  have hunion : (⋃ q, s q) = Set.univ := by
    ext x
    simp [s]
  have hconst (q : G ⧸ U) : ∀ x ∈ s q, g x = ĝ q := by
    intro x hx
    simp only [s, Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [← hx, hĝ]
  have hmeas (q : G ⧸ U) : μ (s q) = 1 := by
    have hset : s q = (fun h => q.out⁻¹ * h) ⁻¹' (U : Set G) := by
      ext x
      simp only [s, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [eq_comm, QuotientGroup.eq]
    rw [hset, measure_preimage_mul, hμ]
  have hint (q : G ⧸ U) : ∫ x in s q, g x ∂μ = ĝ q := by
    rw [setIntegral_congr_fun (hm q) (fun x hx => hconst q x hx), setIntegral_const,
      measureReal_def, hmeas, ENNReal.toReal_one, one_smul]
  have hintegrable (q : G ⧸ U) : IntegrableOn g (s q) μ := by
    have h1 : IntegrableOn (fun _ => ĝ q) (s q) μ := by
      refine integrableOn_const ?_
      rw [hmeas]
      exact ENNReal.one_ne_top
    exact h1.congr_fun (fun x hx => (hconst q x hx).symm) (hm q)
  by_cases hsum : Summable ĝ
  · have hnorm : Summable fun q => ∫ x in s q, ‖g x‖ ∂μ := by
      have h1 (q : G ⧸ U) : ∫ x in s q, ‖g x‖ ∂μ = ‖ĝ q‖ := by
        rw [setIntegral_congr_fun (hm q) (fun x hx => by rw [hconst q x hx]), setIntegral_const,
          measureReal_def, hmeas, ENNReal.toReal_one, one_smul]
      simp_rw [h1]
      exact (summable_norm_iff (E := ℂ)).mpr hsum
    have hI : IntegrableOn g (⋃ q, s q) μ :=
      integrableOn_iUnion_of_summable_integral_norm hintegrable hnorm
    rw [← setIntegral_univ, ← hunion, integral_iUnion hm hd hI]
    exact tsum_congr hint
  · rw [tsum_eq_zero_of_not_summable hsum]
    apply integral_undef
    intro hI
    apply hsum
    have h := hasSum_integral_iUnion hm hd (hI.integrableOn (s := ⋃ q, s q))
    simp_rw [hint] at h
    exact h.summable

end CosetSum

section Chart

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Fintype I] [Nonempty I] in
/-- Torus points with the same Cartan cocharacter differ by a point of the product level. -/
theorem torusι₀_inv_mul_mem_K₀ {t t' : D.T₀} (h : D.cartanOrd₀ t' = D.cartanOrd₀ t) :
    D.torusι₀ (t'⁻¹ * t) ∈ D.K₀ := by
  intro i _
  change ((t'⁻¹ * t) i).val ∈ (D.relative i).base.K.subgroup
  rw [(D.relative i).base.mem_K_iff_diagonalOrd_eq_zero, Pi.mul_apply, Pi.inv_apply,
    SimilitudeModel.diagonalOrd_mul, SimilitudeModel.diagonalOrd_inv]
  have hi : (D.relative i).base.diagonalOrd (t' i) = (D.relative i).base.diagonalOrd (t i) :=
    congrFun h i
  rw [hi, neg_add_cancel]

omit [Fintype I] [Nonempty I] in
theorem torusιₑ_inv_mul_mem_Kₑ {t t' : D.Tₑ} (h : D.cartanOrdₑ t' = D.cartanOrdₑ t) :
    D.torusιₑ (t'⁻¹ * t) ∈ D.Kₑ := by
  intro i _
  change ((t'⁻¹ * t) i).val ∈ (D.relative i).upper.K.subgroup
  rw [(D.relative i).upper.mem_K_iff_diagonalOrd_eq_zero, Pi.mul_apply, Pi.inv_apply,
    SimilitudeModel.diagonalOrd_mul, SimilitudeModel.diagonalOrd_inv]
  have hi : (D.relative i).upper.diagonalOrd (t' i) = (D.relative i).upper.diagonalOrd (t i) :=
    congrFun h i
  rw [hi, neg_add_cancel]

omit [Fintype I] [Nonempty I] in
/-- The relative torus norm maps the extension torus level into the ordinary torus level. -/
theorem torusι₀_torusNorm_mem_K₀ {k : D.Tₑ} (hk : D.torusιₑ k ∈ D.Kₑ) :
    D.torusι₀ (D.torusNorm k) ∈ D.K₀ := by
  have h1 : D.cartanOrdₑ 1 = D.cartanOrdₑ k := by
    funext i
    have ha : (D.relative i).upper.diagonalOrd 1 = 0 :=
      ((D.relative i).upper.mem_K_iff_diagonalOrd_eq_zero 1).mp
        (D.relative i).upper.K.subgroup.one_mem
    have hb : (D.relative i).upper.diagonalOrd (k i) = 0 :=
      ((D.relative i).upper.mem_K_iff_diagonalOrd_eq_zero (k i)).mp (hk i (Set.mem_univ i))
    exact ha.trans hb.symm
  have h2 := D.cartanOrd₀_torusNorm_eq h1
  rw [map_one] at h2
  have h3 := D.torusι₀_inv_mul_mem_K₀ h2
  rwa [inv_one, one_mul] at h3

omit [Nonempty I] in
theorem secondCountableTopology_T₀ : SecondCountableTopology D.T₀ := by
  have (i : I) : SecondCountableTopology (D.relative i).base.T := by
    let := (D.relative i).base.secondCountableTopology_G
    exact IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

omit [Nonempty I] in
theorem secondCountableTopology_Tₑ : SecondCountableTopology D.Tₑ := by
  have (i : I) : SecondCountableTopology (D.relative i).upper.T := by
    let := (D.relative i).upper.secondCountableTopology_G
    exact IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

omit [Nonempty I] in
/-- The product torus level has volume one for the product of the torus Haar measures. -/
theorem pi_torusHaar_comap_K₀ :
    Measure.pi (fun i => (D.relative i).base.torusHaar)
      ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) = 1 := by
  have := fun i => (D.relative i).base.sigmaFinite_torusHaar
  rw [D.comap_K₀_eq_pi, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => SimilitudeModel.torusHaar_level _

omit [Nonempty I] in
theorem pi_torusHaar_comap_Kₑ :
    Measure.pi (fun i => (D.relative i).upper.torusHaar)
      ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) = 1 := by
  have := fun i => (D.relative i).upper.sigmaFinite_torusHaar
  rw [D.comap_Kₑ_eq_pi, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => SimilitudeModel.torusHaar_level _

omit [Fintype I] [Nonempty I] in
/-- The map from classes of the ordinary chart torus modulo its level to classes of the product
torus modulo the product torus level, induced by the inclusion of the chart torus. -/
def chartTorusQuotientMap₀ (c : ChartMultiplierConstraint) :
    D.chartTorus₀ c ⧸ D.chartTorusLevel₀ c → D.T₀ ⧸ D.K₀.comap D.torusι₀ :=
  Quotient.map' Subtype.val fun a b hab => by
    have hab' : a⁻¹ * b ∈ D.chartTorusLevel₀ c := QuotientGroup.leftRel_apply.mp hab
    exact QuotientGroup.leftRel_apply.mpr hab'

omit [Fintype I] [Nonempty I] in
/-- The extension-side analogue of `chartTorusQuotientMap₀`. -/
def chartTorusQuotientMapₑ (c : ChartMultiplierConstraint) :
    D.chartTorusₑ c ⧸ D.chartTorusLevelₑ c → D.Tₑ ⧸ D.Kₑ.comap D.torusιₑ :=
  Quotient.map' Subtype.val fun a b hab => by
    have hab' : a⁻¹ * b ∈ D.chartTorusLevelₑ c := QuotientGroup.leftRel_apply.mp hab
    exact QuotientGroup.leftRel_apply.mpr hab'

omit [Fintype I] [Nonempty I] in
theorem chartTorusQuotientMap₀_mk (c : ChartMultiplierConstraint) (s : D.chartTorus₀ c) :
    D.chartTorusQuotientMap₀ c (s : D.chartTorus₀ c ⧸ D.chartTorusLevel₀ c) =
      ((s.val : D.T₀) : D.T₀ ⧸ D.K₀.comap D.torusι₀) :=
  rfl

omit [Fintype I] [Nonempty I] in
theorem chartTorusQuotientMapₑ_mk (c : ChartMultiplierConstraint) (s : D.chartTorusₑ c) :
    D.chartTorusQuotientMapₑ c (QuotientGroup.mk (s := D.chartTorusLevelₑ c) s) =
      ((s.val : D.Tₑ) : D.Tₑ ⧸ D.Kₑ.comap D.torusιₑ) :=
  rfl

omit [Fintype I] [Nonempty I] in
/-- Distinct chart torus classes stay distinct in the product torus. -/
theorem chartTorusQuotientMap₀_injective (c : ChartMultiplierConstraint) :
    Function.Injective (D.chartTorusQuotientMap₀ c) := by
  intro q q' h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q'
  rw [chartTorusQuotientMap₀_mk, chartTorusQuotientMap₀_mk, QuotientGroup.eq] at h
  exact QuotientGroup.eq.mpr h

omit [Fintype I] [Nonempty I] in
theorem chartTorusQuotientMapₑ_injective (c : ChartMultiplierConstraint) :
    Function.Injective (D.chartTorusQuotientMapₑ c) := by
  intro q q' h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q'
  rw [chartTorusQuotientMapₑ_mk, chartTorusQuotientMapₑ_mk, QuotientGroup.eq] at h
  exact QuotientGroup.eq.mpr h

/-- The chart integral of the Satake coefficients of a chart function against an unramified
character is the product Satake transform of its spherical extension. -/
theorem integral_chartTorus₀_eq_satakeTransform₀ (c : ChartMultiplierConstraint)
    {f : SchwartzBruhat (D.J₀ c)} {F : SchwartzBruhat D.P₀}
    (hF : IsChartSphericalExtension (D.J₀ c) D.K₀ f F)
    (ψ : D.T₀ →* ℂˣ) (hψ : ∀ t, D.torusι₀ t ∈ D.K₀ → ψ t = 1) :
    ∫ t : D.chartTorus₀ c, D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t.val *
      (ψ t.val : ℂ) ∂(D.chartTorusHaar₀ c) = D.satakeTransform₀ F ψ := by
  classical
  have hsc := D.secondCountableTopology_T₀
  have hσ := fun i => (D.relative i).base.sigmaFinite_torusHaar
  have hB := D.borelSpace_T₀
  have hBc := D.borelSpace_chartTorus₀ c
  have hHaar := D.isHaarMeasure_chartTorusHaar₀ c
  let U : Subgroup D.T₀ := D.K₀.comap D.torusι₀
  let g : D.T₀ → ℂ := fun t => D.satakeCoefficient₀ F t * (ψ t : ℂ)
  have hg (t k : D.T₀) (hk : k ∈ U) : g (t * k) = g t := by
    simp only [g, map_mul, hψ k hk, mul_one]
    rw [D.satakeCoefficient₀_mul_of_mem_K hF.spherical t k hk]
  let ĝ : D.T₀ ⧸ U → ℂ := Quotient.lift g fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    rw [← hg a (a⁻¹ * b) hab', mul_inv_cancel_left]
  have hĝ (x : D.T₀) : ĝ (x : D.T₀ ⧸ U) = g x := rfl
  let Uc : Subgroup (D.chartTorus₀ c) := D.chartTorusLevel₀ c
  let ι : D.chartTorus₀ c ⧸ Uc → D.T₀ ⧸ U := D.chartTorusQuotientMap₀ c
  have hι (s : D.chartTorus₀ c) : ι (s : D.chartTorus₀ c ⧸ Uc) = ((s.val : D.T₀) : D.T₀ ⧸ U) :=
    rfl
  have hιinj : Function.Injective ι := D.chartTorusQuotientMap₀_injective c
  have hsupp : Function.support ĝ ⊆ Set.range ι := by
    intro p hp
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective p
    rw [Function.mem_support] at hp
    change g t ≠ 0 at hp
    have hcoef : D.satakeCoefficient₀ F t ≠ 0 := fun h0 => hp (by simp [g, h0])
    have hmem : D.multiplierOrd₀ (D.ν₀ (D.torusι₀ t)) ∈
        D.multiplierOrd₀ '' (D.C₀ c : Set D.A₀) := by
      by_contra hn
      exact hcoef (D.satakeCoefficient₀_eq_zero c hF t hn)
    obtain ⟨t', ht', heq⟩ := (D.multiplierOrd₀_mem_iff c t).mp hmem
    refine ⟨((⟨t', ht'⟩ : D.chartTorus₀ c) : D.chartTorus₀ c ⧸ Uc), ?_⟩
    rw [hι]
    exact QuotientGroup.eq.mpr (D.torusι₀_inv_mul_mem_K₀ heq)
  have hcountT : Countable (D.T₀ ⧸ U) := countable_quotient_of_isOpen D.isOpen_comap_K₀
  have hcountC : Countable (D.chartTorus₀ c ⧸ Uc) := by
    have : SecondCountableTopology (D.chartTorus₀ c) :=
      IsEmbedding.subtypeVal.secondCountableTopology
    exact countable_quotient_of_isOpen (D.isOpen_chartTorusLevel₀ c)
  have hlhs : ∫ t : D.chartTorus₀ c,
      D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t.val * (ψ t.val : ℂ)
        ∂(D.chartTorusHaar₀ c) = ∑' q, ĝ (ι q) := by
    refine integral_eq_tsum_of_quotient _ (D.isOpen_chartTorusLevel₀ c)
      (D.chartTorusHaar₀_level c) fun s => ?_
    rw [hι, hĝ]
    simp only [g]
    rw [D.satakeCoefficient₀_eq_chart c hF s.val s.property]
  have : ∀ i, MeasurableMul (D.relative i).base.T := fun i => inferInstance
  have : ∀ i, (D.relative i).base.torusHaar.IsMulLeftInvariant := fun i => by
    unfold SimilitudeModel.torusHaar; infer_instance
  have := Measure.pi.isMulLeftInvariant (μ := fun i => (D.relative i).base.torusHaar)
  have hrhs : D.satakeTransform₀ F ψ = ∑' p, ĝ p :=
    integral_eq_tsum_of_quotient _ D.isOpen_comap_K₀ D.pi_torusHaar_comap_K₀ hĝ
  rw [hlhs, hrhs, hιinj.tsum_eq hsupp]

/-- The extension-side analogue of `integral_chartTorus₀_eq_satakeTransform₀`. -/
theorem integral_chartTorusₑ_eq_satakeTransformₑ (c : ChartMultiplierConstraint)
    {φ : SchwartzBruhat (D.Jₑ c)} {Φ : SchwartzBruhat D.Pₑ}
    (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ)
    (ψ : D.Tₑ →* ℂˣ) (hψ : ∀ t, D.torusιₑ t ∈ D.Kₑ → ψ t = 1) :
    ∫ t : D.chartTorusₑ c, D.satakeCoefficientₑ (chartTestOnProduct (D.Jₑ c) φ) t.val *
      (ψ t.val : ℂ) ∂(D.chartTorusHaarₑ c) = D.satakeTransformₑ Φ ψ := by
  classical
  have hsc := D.secondCountableTopology_Tₑ
  have hσ := fun i => (D.relative i).upper.sigmaFinite_torusHaar
  have hB := D.borelSpace_Tₑ
  have hBc := D.borelSpace_chartTorusₑ c
  have hHaar := D.isHaarMeasure_chartTorusHaarₑ c
  let U : Subgroup D.Tₑ := D.Kₑ.comap D.torusιₑ
  let g : D.Tₑ → ℂ := fun t => D.satakeCoefficientₑ Φ t * (ψ t : ℂ)
  have hg (t k : D.Tₑ) (hk : k ∈ U) : g (t * k) = g t := by
    simp only [g, map_mul, hψ k hk, mul_one]
    rw [D.satakeCoefficientₑ_mul_of_mem_K hΦ.spherical t k hk]
  let ĝ : D.Tₑ ⧸ U → ℂ := Quotient.lift g fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    rw [← hg a (a⁻¹ * b) hab', mul_inv_cancel_left]
  have hĝ (x : D.Tₑ) : ĝ (x : D.Tₑ ⧸ U) = g x := rfl
  let Uc : Subgroup (D.chartTorusₑ c) := D.chartTorusLevelₑ c
  let ι : D.chartTorusₑ c ⧸ Uc → D.Tₑ ⧸ U := D.chartTorusQuotientMapₑ c
  have hι (s : D.chartTorusₑ c) : ι (s : D.chartTorusₑ c ⧸ Uc) = ((s.val : D.Tₑ) : D.Tₑ ⧸ U) :=
    rfl
  have hιinj : Function.Injective ι := D.chartTorusQuotientMapₑ_injective c
  have hsupp : Function.support ĝ ⊆ Set.range ι := by
    intro p hp
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective p
    rw [Function.mem_support] at hp
    change g t ≠ 0 at hp
    have hcoef : D.satakeCoefficientₑ Φ t ≠ 0 := fun h0 => hp (by simp [g, h0])
    have hmem : D.multiplierOrdₑ (D.νₑ (D.torusιₑ t)) ∈
        D.multiplierOrdₑ '' (D.Cₑ c : Set D.Aₑ) := by
      by_contra hn
      exact hcoef (D.satakeCoefficientₑ_eq_zero c hΦ t hn)
    obtain ⟨t', ht', heq⟩ := (D.multiplierOrdₑ_mem_iff c t).mp hmem
    refine ⟨((⟨t', ht'⟩ : D.chartTorusₑ c) : D.chartTorusₑ c ⧸ Uc), ?_⟩
    rw [hι]
    exact QuotientGroup.eq.mpr (D.torusιₑ_inv_mul_mem_Kₑ heq)
  have hcountT : Countable (D.Tₑ ⧸ U) := countable_quotient_of_isOpen D.isOpen_comap_Kₑ
  have hcountC : Countable (D.chartTorusₑ c ⧸ Uc) := by
    have : SecondCountableTopology (D.chartTorusₑ c) :=
      IsEmbedding.subtypeVal.secondCountableTopology
    exact countable_quotient_of_isOpen (D.isOpen_chartTorusLevelₑ c)
  have hlhs : ∫ t : D.chartTorusₑ c,
      D.satakeCoefficientₑ (chartTestOnProduct (D.Jₑ c) φ) t.val * (ψ t.val : ℂ)
        ∂(D.chartTorusHaarₑ c) = ∑' q, ĝ (ι q) := by
    refine integral_eq_tsum_of_quotient _ (D.isOpen_chartTorusLevelₑ c)
      (D.chartTorusHaarₑ_level c) fun s => ?_
    rw [hι, hĝ]
    simp only [g]
    rw [D.satakeCoefficientₑ_eq_chart c hΦ s.val s.property]
  have : ∀ i, MeasurableMul (D.relative i).upper.T := fun i => inferInstance
  have : ∀ i, (D.relative i).upper.torusHaar.IsMulLeftInvariant := fun i => by
    unfold SimilitudeModel.torusHaar; infer_instance
  have := Measure.pi.isMulLeftInvariant (μ := fun i => (D.relative i).upper.torusHaar)
  have hrhs : D.satakeTransformₑ Φ ψ = ∑' p, ĝ p :=
    integral_eq_tsum_of_quotient _ D.isOpen_comap_Kₑ D.pi_torusHaar_comap_Kₑ hĝ
  rw [hlhs, hrhs, hιinj.tsum_eq hsupp]

/-- For spherical extensions, the chart Satake condition with the normalized chart torus Haar
measures is the product Satake condition. -/
theorem isChartNormPair_iff (c : ChartMultiplierConstraint)
    {f : SchwartzBruhat (D.J₀ c)} {F : SchwartzBruhat D.P₀}
    {φ : SchwartzBruhat (D.Jₑ c)} {Φ : SchwartzBruhat D.Pₑ}
    (hF : IsChartSphericalExtension (D.J₀ c) D.K₀ f F)
    (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ) :
    D.IsChartNormPair c (D.chartTorusHaar₀ c) (D.chartTorusHaarₑ c) f φ ↔
      D.IsProductNormPair F Φ := by
  have hint (χ : D.UnramifiedProductCharacter) :
      ((∫ t : D.chartTorus₀ c, D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t.val *
          (χ.val t.val : ℂ) ∂(D.chartTorusHaar₀ c)) =
        ∫ t : D.chartTorusₑ c, D.satakeCoefficientₑ (chartTestOnProduct (D.Jₑ c) φ) t.val *
          (D.torusNormCharacter χ.val t.val : ℂ) ∂(D.chartTorusHaarₑ c)) ↔
      D.satakeTransform₀ F χ.val = D.satakeTransformₑ Φ (D.torusNormCharacter χ.val) := by
    rw [D.integral_chartTorus₀_eq_satakeTransform₀ c hF χ.val χ.property,
      D.integral_chartTorusₑ_eq_satakeTransformₑ c hΦ (D.torusNormCharacter χ.val)
        fun t ht => χ.property _ (D.torusι₀_torusNorm_mem_K₀ ht)]
  unfold IsChartNormPair IsProductNormPair
  simp only [hint]
  exact ⟨fun h => ⟨hF.spherical, hΦ.spherical, h.2.2⟩,
    fun h => ⟨hF.chart_mem_biInvariant, hΦ.chart_mem_biInvariant, h.2.2⟩⟩

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
