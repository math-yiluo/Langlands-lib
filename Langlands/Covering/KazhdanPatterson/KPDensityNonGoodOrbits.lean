import Langlands.Analysis.FiniteCharacterAverage
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement

/-! # Vanishing of anti-genuine orbital integrals at elements that fail the goodness condition -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (inl mul_inl projection range_inl_eq_ker_projection)
open QuotientIntegration (LeftQuotient rightTranslate exists_pos_smul_eq_of_rightInvariant_quotient)
open TraceFormula (orbitalIntegral twistedCentralizer twistedCentralizer_id twistedOrbitFunction)

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)

/-- Failure of the goodness condition gives a conjugate differing by a nontrivial coefficient. -/
theorem exists_conj_eq_inl_mul_of_not_good (γ : σ.Extension)
    (hγ : ¬ IsGoodCoverElement (projection σ) γ) :
    ∃ (y : σ.Extension) (a : A), a ≠ 1 ∧ y⁻¹ * γ * y = inl σ a * γ := by
  classical
  simp only [IsGoodCoverElement, not_forall] at hγ
  obtain ⟨y, hy, hy'⟩ := hγ
  have hk : y⁻¹ * γ * y * γ⁻¹ ∈ (projection σ).ker := by
    change projection σ (y⁻¹ * γ * y * γ⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_assoc (projection σ y)⁻¹, ← hy.eq, inv_mul_cancel_left, mul_inv_cancel]
  rw [← range_inl_eq_ker_projection] at hk
  obtain ⟨a, ha⟩ := hk
  have hconj : y⁻¹ * γ * y = inl σ a * γ := by rw [ha, inv_mul_cancel_right]
  refine ⟨y, a, ?_, hconj⟩
  intro ha1
  apply hy'
  rw [ha1, map_one, one_mul, mul_assoc] at hconj
  exact (inv_mul_eq_iff_eq_mul.mp hconj).symm

/-- Left multiplication by a conjugator that changes `γ` by a central coefficient
induces a homeomorphism of the quotient by its centralizer. -/
def orbitQuotientLeftTranslate [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (γ : σ.Extension) (y : σ.Extension) (a : A) (hy : y⁻¹ * γ * y = inl σ a * γ) :
    LeftQuotient (twistedCentralizer (MonoidHom.id _) γ) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id _) γ) := by
  have hz (x : σ.Extension) : Commute x (inl σ a) := mul_inl σ x a
  have hconj_comm (t : σ.Extension) :
      Commute (y * t * y⁻¹) γ ↔ Commute t γ := by
    have ht : MulAut.conj y⁻¹ (y * t * y⁻¹) = t := by
      rw [MulAut.conj_apply, inv_inv]
      group
    have hyγ : MulAut.conj y⁻¹ γ = inl σ a * γ := by
      simpa only [MulAut.conj_apply, inv_inv] using hy
    rw [← commute_map_iff (MulAut.conj y⁻¹).injective, ht, hyγ]
    refine ⟨fun h => ?_, fun h => (hz t).mul_right h⟩
    exact mul_left_cancel <| calc
      inl σ a * (t * γ) = t * (inl σ a * γ) := by
        rw [← mul_assoc, ← (hz t).eq, mul_assoc]
      _ = (inl σ a * γ) * t := h.eq
      _ = inl σ a * (γ * t) := mul_assoc _ _ _
  refine Homeomorph.Quotient.congr (Homeomorph.mulLeft y) ?_
  intro s t
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
  change t * s⁻¹ ∈ twistedCentralizer (MonoidHom.id _) γ ↔
    (y * t) * (y * s)⁻¹ ∈ twistedCentralizer (MonoidHom.id _) γ
  have hprod : (y * t) * (y * s)⁻¹ = y * (t * s⁻¹) * y⁻¹ := by group
  rw [hprod]
  simp only [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  exact (hconj_comm (t * s⁻¹)).symm

/-- Anti-genuine orbital integrals at elements failing the goodness condition vanish for
regular nonzero right-invariant quotient measures, as in Li (2012), §5.5. -/
theorem antiGenuine_orbitalIntegral_eq_zero_of_not_good [Finite A]
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
    [LocallyCompactSpace σ.Extension] [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    (ε : FaithfulCoefficientCharacter A) (γ : σ.Extension)
    (hγ : ¬ IsGoodCoverElement (projection σ) γ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ))]
    (μC : Measure (twistedCentralizer (MonoidHom.id _) γ))
    [μC.IsHaarMeasure] [μC.Regular] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ))) [ν.Regular]
    (hν : ν ≠ 0)
    (hright : ∀ g, MeasurePreserving
      (rightTranslate (twistedCentralizer (MonoidHom.id _) γ) g) ν ν)
    (f : σ.Extension → ℂ)
    (hf : ∀ a g, f (inl σ a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) :
    orbitalIntegral γ ν f = 0 := by
  let C := twistedCentralizer (MonoidHom.id σ.Extension) γ
  have hC : IsClosed (C : Set σ.Extension) := by
    change IsClosed {g : σ.Extension | g⁻¹ * γ * g = γ}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  obtain ⟨y, a, ha, hy⟩ := exists_conj_eq_inl_mul_of_not_good σ γ hγ
  have hz (x : σ.Extension) : Commute x (inl σ a) := mul_inl σ x a
  let e := orbitQuotientLeftTranslate σ γ y a hy
  have he : Measurable e := e.continuous.measurable
  have heνright (g : σ.Extension) :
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
  let φ := twistedOrbitFunction (MonoidHom.id σ.Extension) γ f
  let d : ℂ := (ε.val a⁻¹ : ℂˣ)
  have hφ (q : LeftQuotient C) : φ (e q) = d * φ q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change f ((y * x)⁻¹ * γ * (y * x)) = d * f (x⁻¹ * γ * x)
      have hx : (y * x)⁻¹ * γ * (y * x) = inl σ a * (x⁻¹ * γ * x) := calc
        _ = x⁻¹ * (y⁻¹ * γ * y) * x := by group
        _ = x⁻¹ * (inl σ a * γ) * x := by rw [hy]
        _ = _ := by rw [← mul_assoc x⁻¹, (hz x⁻¹).eq]; group
      rw [hx]
      simpa only [d, map_inv] using hf a (x⁻¹ * γ * x)
  let I := ∫ q, φ q ∂ν
  have hscale : (c : ℂ) * I = d * I := calc
    _ = ∫ q, φ q ∂ν.map e := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
    _ = ∫ q, φ (e q) ∂ν := integral_map_equiv e.toMeasurableEquiv φ
    _ = _ := by simp_rw [hφ, integral_const_mul]; rfl
  change I = 0
  by_contra hI
  have hd : (c : ℂ) = d := mul_right_cancel₀ hI hscale
  let := Fintype.ofFinite A
  have hdNorm : ‖d‖ = 1 := Analysis.norm_finiteCharacter ε.val a⁻¹
  have hcOne : c = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, hdNorm] using
      congrArg norm hd
  have hdOne : ε.val a⁻¹ = ε.val 1 := by
    apply Units.ext
    simpa [hcOne, d] using hd.symm
  exact ha (by simpa using ε.property hdOne)

end Langlands.KazhdanPatterson
