import Langlands.Covering.KazhdanPatterson.KPRelativeUnitProduct

/-! # Simultaneous conjugation in the relative unit comparison -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open scoped Classical
open private orbitValue_out comparison_iff centralizer_comap from
  Langlands.Covering.KazhdanPatterson.KPRelativeUnitProduct

/-- Pulling a comparison back through conjugation multiplies the weighted
coefficient by the character of the conjugating element. -/
def KPRelativeUnitConjugation (M : Type*) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] : Prop :=
  ∀ (J : Subgroup M) (g u t : M) (ω : M →* ℂˣ) (a b : ℂ),
    RelativeUnitComparison J (t * g * t⁻¹) (t * u * t⁻¹) ω a b →
      RelativeUnitComparison J g u ω (a * (ω t : ℂ)) b

theorem kpRelativeUnitConjugation {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] : KPRelativeUnitConjugation M := by
  intro J g u t ω a b h
  rw [comparison_iff] at h ⊢
  intro C hg hu hw ν hν hr
  let e : M ≃ₜ* M := {
    MulAut.conj t with
    continuous_toFun := by change Continuous (fun x => t * x * t⁻¹); fun_prop
    continuous_invFun := by change Continuous (fun x => t⁻¹ * x * t); fun_prop }
  let D := C.comap e.symm.toMonoidHom
  have hd : C = D.comap e.toMonoidHom := by
    ext x
    change x ∈ C ↔ e.symm (e x) ∈ C
    rw [e.symm_apply_apply]
  let E₀ := leftQuotientHomeomorphOfOpenHom e.toMonoidHom C D hd e.continuous
    e.toHomeomorph.isOpenMap (fun y => by
      refine ⟨e.symm y, ?_⟩
      change y * (e (e.symm y))⁻¹ ∈ D
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact D.one_mem)
  let E := E₀.trans (rightTranslate D t)
  have he (x : M) : E (Quotient.mk _ x) = Quotient.mk _ (t * x) := by
    change Quotient.mk _ (t * x * t⁻¹ * t) = _
    rw [inv_mul_cancel_right]
  have hdg : D = Subgroup.centralizer {e g} := by unfold D; rw [hg, centralizer_comap]
  have hdu : D = Subgroup.centralizer {e u} := by unfold D; rw [hu, centralizer_comap]
  have hw' (y : M) (hy : y ∈ D) : ω y = 1 := by
    have hh := hw (e.symm y) hy
    change ω (t⁻¹ * y * t) = 1 at hh
    rwa [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul] at hh
  have hr' (y : M) : MeasurePreserving (rightTranslate D y) (ν.map E) (ν.map E) := by
    refine ⟨(rightTranslate D y).continuous.measurable, ?_⟩
    have heq : rightTranslate D y ∘ E = E ∘ rightTranslate C y := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => simp only [Function.comp_apply, he, rightTranslate_mk, mul_assoc]
    rw [Measure.map_map (rightTranslate D y).continuous.measurable E.continuous.measurable,
      heq, ← Measure.map_map E.continuous.measurable (rightTranslate C y).continuous.measurable,
      (hr _).map_eq]
  have hi (v : M) (θ : M →* ℂˣ)
      (hv : D = Subgroup.centralizer {t * v * t⁻¹}) (ht : ∀ y ∈ D, θ y = 1) :
      (∫ q, relativeUnitOrbitValue J (t * v * t⁻¹) θ q.out ∂ν.map E) =
        (θ t : ℂ) * ∫ q, relativeUnitOrbitValue J v θ q.out ∂ν := by
    rw [E.measurableEmbedding.integral_map, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    have heq : E q = leftQuotientMap D (t * q.out) :=
      (congrArg E (Quotient.out_eq q).symm).trans (he q.out)
    rw [heq, orbitValue_out J D _ _ hv ht]
    simp only [relativeUnitOrbitValue, map_mul, Units.val_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  have hm := h D hdg hdu hw' (ν.map E) (Measure.Regular.map E) hr'
  rw [hi u ω hdu hw', hi g 1 hdg (fun _ _ => rfl), MonoidHom.one_apply, Units.val_one,
    one_mul, ← mul_assoc] at hm
  exact hm

end Langlands.KazhdanPatterson
