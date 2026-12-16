import Langlands.Endoscopy.CentralPullbackStatement

/-! # Equivariant representatives in coordinates on the central quotient -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central

open MeasureTheory Langlands.QuotientIntegration

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ A : Subgroup G} (D : Datum Γ A) {Q : Type u} {π : LeftQuotient Γ → Q}
  (S : Section A π)

/-- The character is insensitive to ambiguity in a central translation. -/
theorem chi_eq_of_rightTranslate_eq (y : LeftQuotient Γ) (z w : A)
    (h : rightTranslate Γ z.val y = rightTranslate Γ w.val y) : D.χ z = D.χ w := by
  induction y using Quotient.inductionOn with
  | h g =>
    rw [rightTranslate_mk, rightTranslate_mk, Subgroup.mem_center_iff.mp (D.central z.property),
      Subgroup.mem_center_iff.mp (D.central w.property)] at h
    have hΓ := QuotientGroup.rightRel_apply.mp (Quotient.exact h.symm)
    have hχ := D.intersection (z * w⁻¹) (by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left] using hΓ)
    rw [map_mul, map_inv] at hχ
    exact eq_of_mul_inv_eq_one hχ

/-- The phase recovers the character of any factor relative to the section. -/
theorem phase_translated (z : A) (q : Q) :
    phase D S (translated S z.val q) = D.χ z := by
  apply chi_eq_of_rightTranslate_eq D (S.repr q)
  have h := S.factor (rightTranslate Γ z.val (S.repr q))
  rw [S.invariant z, S.proj_repr] at h
  exact h

theorem phase_repr (q : Q) : phase D S (S.repr q) = 1 := by
  simpa only [translated, Subgroup.coe_one, rightTranslate_one, map_one] using
    phase_translated D S 1 q

theorem phase_rightTranslate (z : A) (y : LeftQuotient Γ) :
    phase D S (rightTranslate Γ z.val y) = phase D S y * D.χ z := by
  have h := phase_translated D S (S.coord y * z) (π y)
  rw [translated, Subgroup.coe_mul, ← rightTranslate_mul, S.factor, map_mul] at h
  exact h

/-- Equivariance passes to right translation on the left quotient by centrality. -/
theorem onQuotient_rightTranslate (φ : Functions Γ) (hφ : TransformsBy Γ A D.χ φ)
    (z : A) (y : LeftQuotient Γ) :
    onQuotient Γ φ (rightTranslate Γ z.val y) = (D.χ z : ℂ) * onQuotient Γ φ y := by
  induction y using Quotient.inductionOn with
  | h g =>
    rw [rightTranslate_mk, Subgroup.mem_center_iff.mp (D.central z.property)]
    exact hφ z g

theorem extend_restrict (φ : Functions Γ) (hφ : TransformsBy Γ A D.χ φ) :
    extend D S (restrict S φ) = onQuotient Γ φ := by
  funext y
  exact (onQuotient_rightTranslate D φ hφ (S.coord y) (S.repr (π y))).symm.trans
    (congrArg (onQuotient Γ φ) (S.factor y))

/-- Every function on the base determines a unique equivariant function on the group. -/
theorem existsUnique_restrict (f : Q → ℂ) :
    ∃! φ : Functions Γ, TransformsBy Γ A D.χ φ ∧ restrict S φ = f := by
  let φ : Functions Γ := ⟨fun g => extend D S f (leftQuotientMap Γ g), by
    intro γ g
    change extend D S f (leftQuotientMap Γ (γ.val * g)) = extend D S f (leftQuotientMap Γ g)
    apply congrArg (extend D S f)
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_cancel_right]
    exact γ.property⟩
  have hφ : onQuotient Γ φ = extend D S f := by
    funext y
    induction y using Quotient.inductionOn with
    | h g => rfl
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · intro z g
    rw [← Subgroup.mem_center_iff.mp (D.central z.property)]
    change extend D S f (rightTranslate Γ z.val (leftQuotientMap Γ g)) =
      (D.χ z : ℂ) * extend D S f (leftQuotientMap Γ g)
    rw [extend, phase_rightTranslate, Circle.coe_mul, S.invariant z, extend, mul_comm _ (D.χ z : ℂ),
      mul_assoc]
  · funext q
    rw [restrict, hφ, extend, phase_repr, Circle.coe_one, one_mul, S.proj_repr]
  · rintro ψ ⟨hψ, hf⟩
    have e := extend_restrict D S ψ hψ
    rw [hf] at e
    apply Subtype.ext
    funext g
    exact congrFun e.symm (leftQuotientMap Γ g)

/-- Section coordinates on actual functions and their square-integrable classes. -/
theorem coordinates : CoordinatesStatement.{u} := by
  intro G _ _ _ Γ A D Q π S
  refine ⟨extend_restrict D S, existsUnique_restrict D S, ?_⟩
  intro _ ν
  constructor
  · intro φ
    constructor
    · rintro ⟨v, ⟨hφ, hv⟩, _⟩
      exact ⟨hφ, (memLp_congr_ae hv).mpr (Lp.memLp v)⟩
    · rintro ⟨hφ, hf⟩
      refine ⟨hf.toLp _, ⟨hφ, hf.coeFn_toLp.symm⟩, ?_⟩
      intro w hw
      exact Lp.ext (hw.2.symm.trans hf.coeFn_toLp.symm)
  · intro v
    obtain ⟨φ, ⟨hφ, hf⟩, _⟩ := existsUnique_restrict D S (v : Q → ℂ)
    exact ⟨φ, hφ, Filter.EventuallyEq.of_eq hf⟩

end Langlands.Endoscopy.RationalPullback.Central
