import Langlands.Covering.KazhdanPatterson.KPDensityNonGoodOrbits
import Langlands.Covering.KazhdanPatterson.KPSimpleTraceFormulaStatement

/-! # Vanishing of non-good terms after passage to the split-center quotient

The translation and measure argument adapts `KPDensityNonGoodOrbits` to a
surjective image of the cover. Only the image group needs a topology.
-/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global
open NormalizedTwoCocycle.Extension (inl mul_inl projection)
open QuotientIntegration (LeftQuotient rightTranslate exists_pos_smul_eq_of_rightInvariant_quotient)
open TraceFormula (orbitalIntegral twistedCentralizer twistedCentralizer_id twistedOrbitFunction)

attribute [local instance] trivialCoefficientAction

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The translation of the centralizer quotient associated to a conjugation
that multiplies the given element by a central element. -/
def kpTraceOrbitTranslate (γ y z : H) (hz : ∀ x, Commute x z) (hy : y⁻¹ * γ * y = z * γ) :
    LeftQuotient (twistedCentralizer (MonoidHom.id _) γ) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id _) γ) := by
  have hconj_comm (t : H) :
      Commute (y * t * y⁻¹) γ ↔ Commute t γ := by
    have ht : MulAut.conj y⁻¹ (y * t * y⁻¹) = t := by
      rw [MulAut.conj_apply, inv_inv]
      group
    have hyγ : MulAut.conj y⁻¹ γ = z * γ := by
      simpa only [MulAut.conj_apply, inv_inv] using hy
    rw [← commute_map_iff (MulAut.conj y⁻¹).injective, ht, hyγ]
    refine ⟨fun h => ?_, fun h => (hz t).mul_right h⟩
    exact mul_left_cancel <| calc
      z * (t * γ) = t * (z * γ) := by
        rw [← mul_assoc, ← (hz t).eq, mul_assoc]
      _ = (z * γ) * t := h.eq
      _ = z * (γ * t) := mul_assoc _ _ _
  refine Homeomorph.Quotient.congr (Homeomorph.mulLeft y) ?_
  intro s t
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
  change t * s⁻¹ ∈ twistedCentralizer (MonoidHom.id _) γ ↔
    (y * t) * (y * s)⁻¹ ∈ twistedCentralizer (MonoidHom.id _) γ
  have hprod : (y * t) * (y * s)⁻¹ = y * (t * s⁻¹) * y⁻¹ := by group
  rw [hprod]
  simp only [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  exact (hconj_comm (t * s⁻¹)).symm

variable [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

/-- A nontrivial unitary factor for translation by the conjugator forces
the orbital integral to vanish. -/
theorem orbitalIntegral_eq_zero_of_central_conjugate (γ y z : H)
    (hz : ∀ x, Commute x z) (hy : y⁻¹ * γ * y = z * γ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ))]
    (μC : Measure (twistedCentralizer (MonoidHom.id _) γ))
    [μC.IsHaarMeasure] [μC.Regular] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ))) [ν.Regular]
    (hν : ν ≠ 0)
    (hright : ∀ g, MeasurePreserving (rightTranslate (twistedCentralizer (MonoidHom.id _) γ) g) ν ν)
    (f : H → ℂ) (d : ℂ) (hdNorm : ‖d‖ = 1) (hdne : d ≠ 1) (hf : ∀ g, f (z * g) = d * f g) :
    orbitalIntegral γ ν f = 0 := by
  let C := twistedCentralizer (MonoidHom.id H) γ
  have hC : IsClosed (C : Set H) := by
    change IsClosed {g : H | g⁻¹ * γ * g = γ}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  let e := kpTraceOrbitTranslate γ y z hz hy
  have he : Measurable e := e.continuous.measurable
  have heνright (g : H) :
      MeasurePreserving (rightTranslate C g) (ν.map e) (ν.map e) := by
    have hg := hright g
    refine ⟨hg.measurable, ?_⟩
    have heR : (rightTranslate C g : LeftQuotient C → LeftQuotient C) ∘ e =
        e ∘ rightTranslate C g := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact congrArg (Quotient.mk _) (mul_assoc y x g)
    rw [Measure.map_map hg.measurable he, heR, ← Measure.map_map he hg.measurable, hg.map_eq]
  let : (ν.map e).Regular := Measure.Regular.map e
  obtain ⟨c, hc, hmap⟩ :=
    exists_pos_smul_eq_of_rightInvariant_quotient C hC μC (ν.map e) ν
      ((Measure.map_ne_zero_iff he.aemeasurable).2 hν) hν heνright hright
  let φ := twistedOrbitFunction (MonoidHom.id H) γ f
  have hφ (q : LeftQuotient C) : φ (e q) = d * φ q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change f ((y * x)⁻¹ * γ * (y * x)) = d * f (x⁻¹ * γ * x)
      have hx : (y * x)⁻¹ * γ * (y * x) = z * (x⁻¹ * γ * x) := calc
        _ = x⁻¹ * (y⁻¹ * γ * y) * x := by group
        _ = x⁻¹ * (z * γ) * x := by rw [hy]
        _ = _ := by rw [← mul_assoc x⁻¹, (hz x⁻¹).eq]; group
      rw [hx]
      exact hf (x⁻¹ * γ * x)
  let I := ∫ q, φ q ∂ν
  have hscale : (c : ℂ) * I = d * I := calc
    _ = ∫ q, φ q ∂ν.map e := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
    _ = ∫ q, φ (e q) ∂ν := integral_map_equiv e.toMeasurableEquiv φ
    _ = _ := by simp_rw [hφ, integral_const_mul]; rfl
  change I = 0
  by_contra hI
  have hd : (c : ℂ) = d := mul_right_cancel₀ hI hscale
  have hcOne : c = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, hdNorm] using
      congrArg norm hd
  exact hdne (by simpa [hcOne] using hd.symm)

/-- Non-good elements of the original cover contribute zero to orbital
integrals in a quotient on which the test function is anti-genuine. -/
theorem antiGenuine_image_orbitalIntegral_eq_zero {G A : Type*} [Group G] [CommGroup A] [Finite A]
    (σ : CentralTwoCocycle G A) (q : σ.Extension →* H) (hq : Function.Surjective q)
    (ε : FaithfulCoefficientCharacter A) (x : σ.Extension)
    (hx : ¬ IsGoodCoverElement (projection σ) x)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (q x)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (q x)))]
    (μC : Measure (twistedCentralizer (MonoidHom.id _) (q x)))
    [μC.IsHaarMeasure] [μC.Regular] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (q x)))) [ν.Regular]
    (hν : ν ≠ 0) (hright : ∀ g, MeasurePreserving
      (rightTranslate (twistedCentralizer (MonoidHom.id _) (q x)) g) ν ν)
    (f : H → ℂ) (hf : ∀ a g, f (q (inl σ a) * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) :
    orbitalIntegral (q x) ν f = 0 := by
  obtain ⟨y, a, ha, hy⟩ := exists_conj_eq_inl_mul_of_not_good σ x hx
  have hz : ∀ g, Commute g (q (inl σ a)) := by
    intro g
    obtain ⟨u, rfl⟩ := hq g
    exact (show Commute u (inl σ a) from mul_inl σ u a).map q
  have hy' : (q y)⁻¹ * q x * q y = q (inl σ a) * q x := by
    simpa only [map_mul, map_inv] using congrArg q hy
  let := Fintype.ofFinite A
  apply orbitalIntegral_eq_zero_of_central_conjugate (q x) (q y) _ hz hy' μC ν hν hright f
    ((ε.val a⁻¹ : ℂˣ) : ℂ) (Analysis.norm_finiteCharacter ε.val a⁻¹)
  · intro he
    have he' : ε.val a⁻¹ = ε.val 1 := Units.ext (by simpa using he)
    exact ha (by simpa using ε.property he')
  · simpa only [map_inv] using hf a

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The non-good terms for the adelic projection vanish in any surjective
image, including the quotient by the lift of the split center. -/
theorem kpAdelic_image_orbitalIntegral_eq_zero_of_not_good [Finite A]
    (q : D.cocycle.Extension →* H) (hq : Function.Surjective q)
    (ε : FaithfulCoefficientCharacter A) (x : D.cocycle.Extension)
    (hx : ¬ IsGoodCoverElement (kpNumberFieldAdelicProjection D) x)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (q x)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (q x)))]
    (μC : Measure (twistedCentralizer (MonoidHom.id _) (q x)))
    [μC.IsHaarMeasure] [μC.Regular] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (q x))))
    (μ : Measure H) (hν : QuotientIntegration.IsCompatible
      (twistedCentralizer (MonoidHom.id _) (q x)) μ μC ν)
    (f : H → ℂ) (hf : ∀ a g, f (q (inl D.cocycle a) * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) :
    orbitalIntegral (q x) ν f = 0 := by
  have hbad : ¬ IsGoodCoverElement (projection D.cocycle) x := by
    intro h
    apply hx
    intro y hy
    apply h y
    exact Commute.of_map (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).toMulEquiv.injective hy
  have : ν.Regular := hν.regular
  exact antiGenuine_image_orbitalIntegral_eq_zero D.cocycle q hq ε x hbad μC ν hν.nonzero
    hν.right_invariant f hf

end Langlands.KazhdanPatterson
