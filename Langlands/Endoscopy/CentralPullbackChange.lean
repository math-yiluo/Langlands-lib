import Langlands.Endoscopy.CentralPullbackStatement
import Langlands.Endoscopy.CentralPullbackCoordinates
import Mathlib.MeasureTheory.Function.Holder

/-! # Change of section on the central quotient -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

open scoped ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ A : Subgroup G} (D : Datum Γ A) {Q : Type u} {π : LeftQuotient Γ → Q}
  (S S' : Section A π)

/-- The new phase followed by the transition recovers the old phase. -/
theorem phase_mul_transition (y : LeftQuotient Γ) :
    phase D S' y * transition D S S' (π y) = phase D S y := by
  have h := phase_rightTranslate D S (S'.coord y) (S'.repr (π y))
  rw [S'.factor] at h
  exact (mul_comm _ _).trans h.symm

/-- Evaluate the reconstruction of an equivariant function at the new section. -/
theorem restrict_change (φ : Functions Γ) (hφ : TransformsBy Γ A D.χ φ) (q : Q) :
    restrict S' φ q = (transition D S S' q : ℂ) * restrict S φ q := by
  have h := congrFun (extend_restrict D S φ hφ) (S'.repr q)
  rw [extend, S'.proj_repr] at h
  exact h.symm

include D in
private theorem translated_change (x : G) (q : Q) :
    translated S' x q = rightTranslate Γ (S.coord (S'.repr q)).val (translated S x q) := by
  have h := S.factor (S'.repr q)
  rw [S'.proj_repr] at h
  unfold translated
  rw [rightTranslate_mul, Subgroup.mem_center_iff.mp (D.central (S.coord (S'.repr q)).property) x,
    ← rightTranslate_mul, h]

private theorem symm_translate (z : A) (y : LeftQuotient Γ) :
    (quotientAutomorphism Γ D.θ D.rational).symm (rightTranslate Γ z.val y) =
      rightTranslate Γ ((subgroupAutomorphism A D.θ D.stable).symm z).val
        ((quotientAutomorphism Γ D.θ D.rational).symm y) := by
  induction y using Quotient.inductionOn with
  | h g => rw [rightTranslate_mk, quotientAutomorphism_symm_mk, map_mul,
      quotientAutomorphism_symm_mk, rightTranslate_mk, subgroupAutomorphism_symm_apply]

/-- The central shift of the initial point passes through the inverse twist. -/
private theorem twisted_change (a : G) (q : Q) :
    twisted D S' a q = rightTranslate Γ
      ((subgroupAutomorphism A D.θ D.stable).symm (S.coord (S'.repr q))).val
      (twisted D S a q) := by
  unfold twisted
  rw [translated_change D S S', symm_translate]

/-- The twisted base map is intrinsic and the two multipliers differ by the
transition phases at its source and target. -/
theorem multiplier_change (a : G) (q : Q) :
    π (twisted D S' a q) = π (twisted D S a q) ∧
    multiplier D S' a q * transition D S S' (π (twisted D S a q)) =
      transition D S S' q * multiplier D S a q := by
  let w := (subgroupAutomorphism A D.θ D.stable).symm (S.coord (S'.repr q))
  have hπ : π (twisted D S' a q) = π (twisted D S a q) := by
    rw [twisted_change D S S', S.invariant w]
  have hw : D.χ w * D.ω w.val = transition D S S' q := by
    rw [← D.compatible, show subgroupAutomorphism A D.θ D.stable w = S.coord (S'.repr q)
      from (subgroupAutomorphism A D.θ D.stable).apply_symm_apply _]
    rfl
  refine ⟨hπ, ?_⟩
  unfold multiplier
  rw [← hπ, mul_assoc, phase_mul_transition, twisted_change D S S',
    quotientUnitaryWeight_rightTranslate, phase_rightTranslate D S w, ← hw]
  ac_rfl

/-- The corresponding multiplier identity for ordinary translations. -/
theorem translated_phase_change (x : G) (q : Q) :
    π (translated S' x q) = π (translated S x q) ∧
    phase D S' (translated S' x q) * transition D S S' (π (translated S x q)) =
      transition D S S' q * phase D S (translated S x q) := by
  have he : π (translated S' x q) = π (translated S x q) := by
    rw [translated_change D S S', S.invariant]
  refine ⟨he, ?_⟩
  rw [← he, phase_mul_transition, translated_change D S S', phase_rightTranslate, mul_comm]
  rfl

variable [MeasurableSpace Q] {ν : Measure Q}

/-- Both directions of the base twist and each right translation are independent
of the choice of section. -/
theorem invariant_change (h : Invariant D S ν) : Invariant D S' ν := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have he : π ∘ translated S' x = π ∘ translated S x := by
      funext q
      rw [Function.comp_apply, translated_change D S S', S.invariant, Function.comp_apply]
    rw [he]
    exact h.1 x
  · have he : π ∘ (quotientAutomorphism Γ D.θ D.rational).symm ∘ S'.repr =
        π ∘ (quotientAutomorphism Γ D.θ D.rational).symm ∘ S.repr := by
      funext q
      simpa only [Function.comp_apply, twisted, translated, rightTranslate_one] using
        (multiplier_change D S S' 1 q).1
    rw [he]
    exact h.2.1
  · have he : π ∘ (quotientAutomorphism Γ D.θ D.rational) ∘ S'.repr =
        π ∘ (quotientAutomorphism Γ D.θ D.rational) ∘ S.repr := by
      funext q
      have hf := S.factor (S'.repr q)
      rw [S'.proj_repr] at hf
      have ha (y : LeftQuotient Γ) (z : A) :
          quotientAutomorphism Γ D.θ D.rational (rightTranslate Γ z.val y) =
          rightTranslate Γ (subgroupAutomorphism A D.θ D.stable z).val
            (quotientAutomorphism Γ D.θ D.rational y) := by
        induction y using Quotient.inductionOn with
        | h g => rw [rightTranslate_mk, quotientAutomorphism_mk, map_mul,
            quotientAutomorphism_mk, rightTranslate_mk, subgroupAutomorphism_apply]
      simp only [Function.comp_apply]
      rw [← hf, ha, S.invariant]
    rw [he]
    exact h.2.2

private theorem twisted_preserves (h : Invariant D S ν) (a : G) :
    MeasurePreserving (π ∘ twisted D S a) ν ν := by
  let α := (quotientAutomorphism Γ D.θ D.rational).symm
  have he (y : LeftQuotient Γ) : π (α y) = π (α (S.repr (π y))) := by
    have hf := congrArg (π ∘ α) (S.factor y)
    simp only [Function.comp_apply, α, symm_translate, S.invariant] at hf
    exact hf.symm
  have : π ∘ twisted D S a = (π ∘ α ∘ S.repr) ∘ (π ∘ translated S a) :=
    funext fun q => he (translated S a q)
  rw [this]
  exact h.2.1.comp (h.1 a)

variable [MeasurableSpace (LeftQuotient Γ)]

/-- Changing sections preserves square integrability, including a.e. strong
measurability of the restriction. -/
theorem memLp_restrict_change (hS : MeasurableSection D S) (hS' : MeasurableSection D S')
    {φ : Functions Γ} (hφ : TransformsBy Γ A D.χ φ) (hf : MemLp (restrict S φ) 2 ν) :
    MemLp (restrict S' φ) 2 ν := by
  have hb : Measurable (fun q => (transition D S S' q : ℂ)) := hS.2.comp hS'.1
  rw [funext (restrict_change D S S' φ hφ)]
  refine hf.of_le (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun q => by rw [norm_mul, Circle.norm_coe, one_mul]

/-- The transition acts by the product of an `L∞` function and an `L²` class.
Surjectivity follows by taking an actual representative in the new section. -/
theorem exists_transition_unitary (ν : Measure Q) (hS : MeasurableSection D S)
    (hS' : MeasurableSection D S') :
    ∃ U : UnitaryOp ν, ∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q => (transition D S S' q : ℂ) * v q := by
  let b := transition D S S'
  have hb : Measurable (fun q => (b q : ℂ)) := hS.2.comp hS'.1
  have hbtop : MemLp (fun q => (b q : ℂ)) ∞ ν :=
    memLp_top_of_bound hb.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => (Circle.norm_coe _).le)
  let M := (ContinuousLinearMap.mul ℂ ℂ).holderₗ ν ∞ 2 2 (hbtop.toLp _)
  have hM (v : Lp ℂ 2 ν) : (M v : Q → ℂ) =ᵐ[ν] fun q => (b q : ℂ) * v q := by
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hbtop.toLp _) v,
      hbtop.coeFn_toLp] with q hm he
    change M v q = (hbtop.toLp _ q) * v q at hm
    rw [hm, he]
  have hnorm (v : Lp ℂ 2 ν) : ‖M v‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [hM v] with q he
    rw [he, norm_mul, Circle.norm_coe, one_mul]
  have hsurj : Function.Surjective M := by
    intro w
    obtain ⟨φ, hφ, hw⟩ := ((coordinates D S').2.2 ν).2 w
    have hf := memLp_restrict_change D S' S hS' hS hφ ((memLp_congr_ae hw).mpr (Lp.memLp w))
    refine ⟨hf.toLp _, Lp.ext ?_⟩
    filter_upwards [hM (hf.toLp _), hf.coeFn_toLp, hw] with q he hv hwq
    rw [he, hv, ← hwq, restrict_change D S S' φ hφ]
  exact ⟨LinearIsometryEquiv.ofSurjective (⟨M, hnorm⟩ : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν) hsurj, hM⟩

/-- A pointwise change of multipliers gives an intertwiner on classes by
pulling back one a.e. equality along the common base map. -/
private theorem intertwine_of_transition (b : Q → Circle) (U : UnitaryOp ν)
    (hU : ∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q => (b q : ℂ) * v q)
    (f f' : Q → Q) (m m' : Q → Circle) (hf : MeasurePreserving f ν ν)
    (he : ∀ q, f' q = f q ∧ m' q * b (f q) = b q * m q)
    (L L' : UnitaryOp ν)
    (hL : ∀ v, (L v : Q → ℂ) =ᵐ[ν] fun q => (m q : ℂ) * v (f q))
    (hL' : ∀ v, (L' v : Q → ℂ) =ᵐ[ν] fun q => (m' q : ℂ) * v (f' q))
    (v : Lp ℂ 2 ν) : U (L v) = L' (U v) := by
  apply Lp.ext
  filter_upwards [hU (L v), hL v, hL' (U v), hf.quasiMeasurePreserving.ae_eq_comp (hU v)]
    with q hu hl hl' hv
  simp only [Function.comp_apply] at hv
  rw [hu, hl, hl', (he q).1, hv, ← mul_assoc, ← mul_assoc, ← Circle.coe_mul,
    ← Circle.coe_mul, (he q).2]

/-- With the projection and measure fixed, the transition is a unitary change
of coordinates intertwining the two actions for all realizations. -/
theorem changeSection : ChangeStatement.{u} := by
  intro G _ _ _ Γ A D _ _ Q _ π S S' ν _ _ hS hS' hI
  let b := transition D S S'
  obtain ⟨U, hU⟩ := exists_transition_unitary D S S' ν hS hS'
  refine ⟨invariant_change D S S' hI, ?_, multiplier_change D S S', U, hU, ?_, ?_⟩
  · intro φ hφ
    exact ⟨restrict_change D S S' φ hφ, memLp_restrict_change D S' S hS' hS hφ,
      memLp_restrict_change D S S' hS hS' hφ⟩
  · intro φ v
    refine and_congr_right fun hφ => ?_
    constructor
    · intro hv
      filter_upwards [hv, hU v] with q he hu
      rw [restrict_change D S S' φ hφ, he, hu]
    · intro hv
      filter_upwards [hv, hU v] with q he hu
      apply mul_left_cancel₀ (Circle.coe_ne_zero (b q))
      rw [← restrict_change D S S' φ hφ, he, hu]
  · intro R T R' T' h h'
    constructor
    · intro x
      exact intertwine_of_transition b U hU (π ∘ translated S x) (π ∘ translated S' x)
        (phase D S ∘ translated S x) (phase D S' ∘ translated S' x)
        (hI.1 x) (translated_phase_change D S S' x) (R x) (R' x) (h.1 x) (h'.1 x)
    · intro d a
      exact intertwine_of_transition b U hU (π ∘ twisted D S a) (π ∘ twisted D S' a)
        (multiplier D S a) (multiplier D S' a) (twisted_preserves D S hI a)
        (multiplier_change D S S' a) (T d a) (T' d a) (h.2 d a) (h'.2 d a)

end Langlands.Endoscopy.RationalPullback.Central
