import Langlands.Endoscopy.CentralPullbackCoordinates
import Langlands.Endoscopy.RationalPullbackProof

/-! # Unitary twisted pullback in central quotient coordinates -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

section Unitary

variable {Q : Type u} [MeasurableSpace Q] (ν : Measure Q)

private theorem memLp_phase_mul (w : Q → Circle) (hw : Measurable fun q => (w q : ℂ))
    (v : Lp ℂ 2 ν) : MemLp (fun q => (w q : ℂ) * v q) 2 ν := by
  refine (Lp.memLp v).of_le_mul (c := 1)
    (hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  exact Filter.Eventually.of_forall fun q => by rw [norm_mul, Circle.norm_coe]

/-- A measurable phase on the base gives a unitary on section coordinates. -/
theorem exists_phase_unitary (w : Q → Circle) (hw : Measurable fun q => (w q : ℂ)) :
    ∃ U : UnitaryOp ν, ∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q => (w q : ℂ) * v q := by
  let M (v : Lp ℂ 2 ν) := (memLp_phase_mul ν w hw v).toLp _
  have hM (v : Lp ℂ 2 ν) : (M v : Q → ℂ) =ᵐ[ν] fun q => (w q : ℂ) * v q :=
    (memLp_phase_mul ν w hw v).coeFn_toLp
  let L : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν := {
    toFun := M
    map_add' := by
      intro v t
      apply Lp.ext
      filter_upwards [hM (v + t), hM v, hM t, Lp.coeFn_add v t, Lp.coeFn_add (M v) (M t)]
        with q hs hv ht ha hb
      simp only [hs, hb, Pi.add_apply, ha, hv, ht, mul_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hM (c • v), hM v, Lp.coeFn_smul c v, Lp.coeFn_smul c (M v)]
        with q hs hv ha hb
      simp only [RingHom.id_apply, hs, hb, ha, Pi.smul_apply, hv, smul_eq_mul, mul_left_comm]
    norm_map' := by
      intro v
      rw [Lp.norm_def, Lp.norm_def]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (M v)) (Lp.aestronglyMeasurable v)
      filter_upwards [hM v] with q hq
      rw [hq, norm_mul, Circle.norm_coe, one_mul] }
  have hL : Function.Surjective L := by
    intro v
    have h := memLp_phase_mul ν (fun q => (w q)⁻¹) hw.inv v
    refine ⟨h.toLp _, Lp.ext ?_⟩
    change (M (h.toLp _) : Q → ℂ) =ᵐ[ν] (v : Q → ℂ)
    filter_upwards [hM (h.toLp _), h.coeFn_toLp] with q h₁ h₂
    rw [h₁, h₂, Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  exact ⟨LinearIsometryEquiv.ofSurjective L hL, hM⟩

/-- A measure-preserving base equivalence followed on functions by a phase. -/
private theorem exists_weighted_pullback (e : Q ≃ᵐ Q) (he : MeasurePreserving e ν ν)
    (w : Q → Circle) (hw : Measurable fun q => (w q : ℂ)) :
    ∃ U : UnitaryOp ν, ∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q => (w q : ℂ) * v (e q) := by
  have hs : Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ e he :
      Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν) := by
    intro v
    refine ⟨Lp.compMeasurePreserving e.symm he.symm v, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm he.symm v) = v
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp only [e.symm_comp_self]
    exact Lp.compMeasurePreserving_id_apply v
  obtain ⟨M, hM⟩ := exists_phase_unitary ν w hw
  refine ⟨(LinearIsometryEquiv.ofSurjective _ hs).trans M, fun v => ?_⟩
  refine (hM (Lp.compMeasurePreserving e he v)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving v he] with q hq
  exact congrArg ((w q : ℂ) * ·) hq

end Unitary

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ A : Subgroup G} (D : Datum Γ A) {Q : Type u} {π : LeftQuotient Γ → Q}
  (S : Section A π)

/-- A map intertwining central translations descends to the base. -/
private theorem proj_of_intertwines (F : LeftQuotient Γ → LeftQuotient Γ) (σ : A → A)
    (h : ∀ (z : A) t, rightTranslate Γ (σ z).val (F t) = F (rightTranslate Γ z.val t))
    (y : LeftQuotient Γ) : π (F (S.repr (π y))) = π (F y) := by
  calc
    _ = π (rightTranslate Γ (σ (S.coord y)).val (F (S.repr (π y)))) := (S.invariant _ _).symm
    _ = _ := by rw [h, S.factor]

include D in
/-- The projected right translation ignores the choice of central representative. -/
theorem proj_translated_proj (x : G) (y : LeftQuotient Γ) :
    π (translated S x (π y)) = π (rightTranslate Γ x y) := by
  refine proj_of_intertwines S (rightTranslate Γ x) id ?_ y
  intro z t
  rw [id, rightTranslate_mul, rightTranslate_mul, Subgroup.mem_center_iff.mp (D.central z.property)]

/-- Projection after inverse twisting is constant on central orbits. -/
theorem proj_symm_proj (y : LeftQuotient Γ) :
    π ((quotientAutomorphism Γ D.θ D.rational).symm (S.repr (π y))) =
      π ((quotientAutomorphism Γ D.θ D.rational).symm y) := by
  refine proj_of_intertwines S (quotientAutomorphism Γ D.θ D.rational).symm
    (subgroupAutomorphism A D.θ D.stable).symm ?_ y
  intro z t
  induction t using Quotient.inductionOn with
  | h g => simp only [rightTranslate_mk, quotientAutomorphism_symm_mk,
      subgroupAutomorphism_symm_apply, map_mul]

/-- Projection after forward twisting is constant on central orbits. -/
theorem proj_forward_proj (y : LeftQuotient Γ) :
    π (quotientAutomorphism Γ D.θ D.rational (S.repr (π y))) =
      π (quotientAutomorphism Γ D.θ D.rational y) := by
  refine proj_of_intertwines S (quotientAutomorphism Γ D.θ D.rational)
    (subgroupAutomorphism A D.θ D.stable) ?_ y
  intro z t
  induction t using Quotient.inductionOn with
  | h g => simp only [rightTranslate_mk, quotientAutomorphism_mk,
      subgroupAutomorphism_apply, map_mul]

variable [MeasurableSpace Q] (ν : Measure Q)

/-- Measure preservation of the twisted base map follows by composition. -/
theorem measurePreserving_twisted (hν : Invariant D S ν) (a : G) :
    MeasurePreserving (π ∘ twisted D S a) ν ν := by
  have e : π ∘ twisted D S a = (π ∘ (quotientAutomorphism Γ D.θ D.rational).symm ∘ S.repr) ∘
      (π ∘ translated S a) := funext fun q => (proj_symm_proj D S (translated S a q)).symm
  rw [e]
  exact hν.2.1.comp (hν.1 a)

private theorem exists_translation_equiv (hν : Invariant D S ν) (x : G) :
    ∃ e : Q ≃ᵐ Q, ⇑e = π ∘ translated S x := by
  have h (g : G) (q : Q) : π (translated S g⁻¹ (π (translated S g q))) = q := by
    rw [proj_translated_proj D S, translated, rightTranslate_mul, mul_inv_cancel,
      rightTranslate_one, S.proj_repr]
  exact ⟨{ toFun := π ∘ translated S x
           invFun := π ∘ translated S x⁻¹
           left_inv := h x
           right_inv := fun q => by simpa only [inv_inv, Function.comp_apply] using h x⁻¹ q
           measurable_toFun := (hν.1 x).measurable
           measurable_invFun := (hν.1 x⁻¹).measurable }, rfl⟩

private theorem exists_twisted_equiv (hν : Invariant D S ν) (a : G) :
    ∃ e : Q ≃ᵐ Q, ⇑e = π ∘ twisted D S a := by
  obtain ⟨e, he⟩ := exists_translation_equiv D S ν hν a
  let F := quotientAutomorphism Γ D.θ D.rational
  let i : Q ≃ᵐ Q := {
    toFun := π ∘ F.symm ∘ S.repr
    invFun := π ∘ F ∘ S.repr
    left_inv := by
      intro q
      simp only [Function.comp_apply, F, proj_forward_proj, Homeomorph.apply_symm_apply,
        S.proj_repr]
    right_inv := by
      intro q
      simp only [Function.comp_apply, F, proj_symm_proj, Homeomorph.symm_apply_apply,
        S.proj_repr]
    measurable_toFun := hν.2.1.measurable
    measurable_invFun := hν.2.2 }
  refine ⟨e.trans i, ?_⟩
  funext q
  change i (e q) = _
  rw [he]
  exact proj_symm_proj D S (translated S a q)

section Realization

variable [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]

/-- The prescribed base maps and phases define families of unitary operators. -/
theorem exists_realizes (hω : Continuous D.ω) (hS : MeasurableSection D S)
    (hν : Invariant D S ν) : ∃ R T, Realizes D S ν R T := by
  have ht (x : G) : Measurable (translated S x) :=
    (rightTranslate Γ x).continuous.measurable.comp hS.1
  have hr (x : G) : ∃ U : UnitaryOp ν, ∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q =>
      (phase D S (translated S x q) : ℂ) * v (π (translated S x q)) := by
    obtain ⟨e, he⟩ := exists_translation_equiv D S ν hν x
    have hm : MeasurePreserving e ν ν := he.symm ▸ hν.1 x
    have H := exists_weighted_pullback ν e hm (phase D S ∘ translated S x) (hS.2.comp (ht x))
    rw [he] at H
    exact H
  have hi (a : G) : ∃ U : UnitaryOp ν, ∀ v, (U v : Q → ℂ) =ᵐ[ν] fun q =>
      (multiplier D S a q : ℂ) * v (π (twisted D S a q)) := by
    obtain ⟨e, he⟩ := exists_twisted_equiv D S ν hν a
    have hm : MeasurePreserving e ν ν := he.symm ▸ measurePreserving_twisted D S ν hν a
    have htw : Measurable (twisted D S a) :=
      (quotientAutomorphism Γ D.θ D.rational).symm.continuous.measurable.comp (ht a)
    have hw : Measurable fun q => (multiplier D S a q : ℂ) := by
      simp only [multiplier, Circle.coe_mul]
      exact ((continuous_quotientUnitaryWeight Γ D.ω D.trivial hω).subtype_val.measurable.comp
        htw).mul (hS.2.comp htw)
    have H := exists_weighted_pullback ν e hm (multiplier D S a) hw
    rw [he] at H
    exact H
  choose R hR using hr
  choose T hT using hi
  exact ⟨R, fun _ => T, hR, fun _ => hT⟩

end Realization

section Representatives

variable {D S ν} {R : G → UnitaryOp ν} {T : Γ → G → UnitaryOp ν}
  {φ ψ : Functions Γ} {v t : Lp ℂ 2 ν}

/-- Equal actual functions represent equal vectors. -/
theorem Represents.eq_of_eq (hv : Represents D S ν φ v) (ht : Represents D S ν ψ t)
    (e : φ = ψ) : v = t := by
  subst ψ
  exact Lp.ext (hv.2.symm.trans ht.2)

theorem Represents.smul (hv : Represents D S ν φ v) (c : ℂ) :
    Represents D S ν (c • φ) (c • v) := by
  constructor
  · intro z g
    change c * φ.val (z.val * g) = (D.χ z : ℂ) * (c * φ.val g)
    rw [hv.1 z g, mul_left_comm]
  · have e (y : LeftQuotient Γ) : onQuotient Γ (c • φ) y = c * onQuotient Γ φ y := by
      induction y using Quotient.inductionOn with
      | h g => rfl
    filter_upwards [hv.2, Lp.coeFn_smul c v] with q hq hs
    rw [restrict, e, hs, Pi.smul_apply, smul_eq_mul]
    exact congrArg (c * ·) hq

/-- The positive right translate of any representative represents the specified vector. -/
theorem Realizes.right (h : Realizes D S ν R T) (hν : Invariant D S ν)
    (hv : Represents D S ν φ v) (x : G) :
    Represents D S ν (rightAction Γ x φ) (R x v) := by
  constructor
  · intro z g
    change φ.val (z.val * g * x) = (D.χ z : ℂ) * φ.val (g * x)
    rw [mul_assoc, hv.1 z]
  · have e (y : LeftQuotient Γ) : onQuotient Γ (rightAction Γ x φ) y =
        onQuotient Γ φ (rightTranslate Γ x y) := by
      induction y using Quotient.inductionOn with
      | h g => rfl
    refine Filter.EventuallyEq.trans ?_ (h.1 x v).symm
    filter_upwards [(hν.1 x).quasiMeasurePreserving.ae_eq_comp hv.2] with q hq
    rw [restrict, e, ← extend_restrict D S φ hv.1, extend]
    exact congrArg ((phase D S (translated S x q) : ℂ) * ·) hq

/-- Apply the rational chart formula before passing to almost-everywhere classes. -/
theorem Realizes.twist (h : Realizes D S ν R T) (hν : Invariant D S ν)
    (hv : Represents D S ν φ v) (d : Γ) (a : G) :
    Represents D S ν (action Γ D.θ.toMulEquiv D.rational D.ω D.trivial d a φ) (T d a v) := by
  constructor
  · exact ((pointwise Γ D.θ.toMulEquiv D.rational D.ω D.trivial d a).2.2.1
      A D.central D.χ φ hv.1).2 D.stable D.compatible
  · let F := (quotientAutomorphism Γ D.θ D.rational).symm
    have e (y : LeftQuotient Γ) :
        onQuotient Γ (action Γ D.θ.toMulEquiv D.rational D.ω D.trivial d a φ) y =
        (quotientUnitaryWeight Γ D.ω D.trivial (F (rightTranslate Γ a y)) : ℂ) *
          onQuotient Γ φ (F (rightTranslate Γ a y)) := by
      induction y using Quotient.inductionOn with
      | h g => exact action_apply Γ D.θ.toMulEquiv D.rational D.ω D.trivial d a φ g
    refine Filter.EventuallyEq.trans ?_ (h.2 d a v).symm
    filter_upwards [(measurePreserving_twisted D S ν hν a).quasiMeasurePreserving.ae_eq_comp
      hv.2] with q hq
    rw [restrict, e, ← extend_restrict D S φ hv.1, extend, ← mul_assoc]
    exact congrArg ((multiplier D S a q : ℂ) * ·) hq

end Representatives

/-- The unitary twisted action, its representative formulas and its laws. -/
theorem unitaryAction : ActionStatement.{u} := by
  intro G _ _ _ Γ A D _ _ Q _ π S ν hω _ hS hν
  refine ⟨exists_realizes D S ν hω hS hν, ?_⟩
  intro R T h
  have rep := ((coordinates D S).2.2 ν).2
  refine ⟨fun φ v hv => ⟨h.right hν hv, h.twist hν hv⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨φ, hv⟩ := rep v
    apply (h.right hν hv 1).eq_of_eq hv
    rw [map_one]
    rfl
  · intro x y v
    obtain ⟨φ, hv⟩ := rep v
    apply (h.right hν hv (x * y)).eq_of_eq (h.right hν (h.right hν hv y) x)
    rw [map_mul]
    rfl
  · intro z v
    obtain ⟨φ, hv⟩ := rep v
    apply (h.right hν hv z.val).eq_of_eq (hv.smul (D.χ z : ℂ))
    apply Subtype.ext
    funext g
    change φ.val (g * z.val) = (D.χ z : ℂ) * φ.val g
    rw [Subgroup.mem_center_iff.mp (D.central z.property), hv.1 z]
  · intro d e a
    apply LinearIsometryEquiv.ext
    intro v
    exact Lp.ext ((h.2 d a v).trans (h.2 e a v).symm)
  · intro d a x y v
    obtain ⟨φ, hv⟩ := rep v
    have ht := h.right hν (h.twist hν (h.right hν hv y) d a) x
    exact (h.twist hν hv d (x * a * D.θ y)).eq_of_eq (ht.smul (D.ω y : ℂ))
      ((pointwise Γ D.θ.toMulEquiv D.rational D.ω D.trivial d a).2.1 x y φ)

end Langlands.Endoscopy.RationalPullback.Central
