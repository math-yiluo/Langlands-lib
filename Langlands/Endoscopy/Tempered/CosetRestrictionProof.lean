import Langlands.Endoscopy.Tempered.CosetRestrictionStatement

/-! # The twisted trace of a test function supported on a coset of an open subgroup -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe g v

/-- The twisted distribution of `π` with operator `A` at the zero extension of `f` moved
to the coset `rH` equals the twisted distribution of `π|_H` with operator `A ∘ π(r)` at `f`,
for the restricted Haar measure on `H`. -/
theorem cosetRestriction : CosetRestrictionStatement.{g, v} := by
  intro G _ _ _ _ _ _ _ _ H hH _ _ _ μ _ ν _ hν V _ _ π ha hb r A f
  subst hν
  -- The zero extension of `f` acts on `V` as `f` acts through the restricted representation.
  have hext : ∀ x : V,
      Hecke.integratedAction μ π ha.1 (SchwartzBruhat.extendZero hH f) x =
        Hecke.integratedAction (μ.comap ((↑) : H → G)) (π.comp H.subtype) hb.1 f x := by
    intro x
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro L
    rw [map_sub, sub_eq_zero, Hecke.integratedAction_dual, Hecke.integratedAction_dual]
    let F : G → ℂ := fun y => SchwartzBruhat.extendZero hH f y * L (π y x)
    have hF : (H : Set G).indicator F = F := by
      funext y
      by_cases hy : y ∈ H
      · exact Set.indicator_of_mem (show y ∈ (H : Set G) from hy) F
      · rw [Set.indicator_of_notMem (show y ∉ (H : Set G) from hy)]
        simp only [F, SchwartzBruhat.extendZero_apply_of_not_mem hH f
          (show y ∉ (H : Set G) from hy), zero_mul]
    change ∫ y, F y ∂μ = _
    rw [← hF, ← integral_comap_subtypeVal H hH μ F]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [F, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
    rw [SchwartzBruhat.extendZero_apply_of_mem hH f (show (h : G) ∈ (H : Set G) from h.2)]
    rfl
  -- Translating to the coset `rH` composes with `π r` on the left.
  have hT : Hecke.integratedAction μ π ha.1 (cosetTest H hH r f) =
      π r ∘ₗ Hecke.integratedAction (μ.comap ((↑) : H → G)) (π.comp H.subtype) hb.1 f := by
    ext x
    change Hecke.integratedAction μ π ha.1
      (Hecke.TestFunction.leftTranslate r (SchwartzBruhat.extendZero hH f)) x = _
    rw [Hecke.integratedAction_leftTranslate, hext]
    rfl
  -- Cyclicity of the finite-rank trace moves `π r` to the right of `A`.
  let TH := Character.finiteRankIntegratedAction (μ.comap ((↑) : H → G)) (π.comp H.subtype) hb f
  have key := FiniteRankEnd.trace_comp_of_hasNoetherianRange (TH.val ∘ₗ A)
    (TH.property.comp_right A) (π r)
  rw [twistedDistribution_apply, twistedDistribution_apply]
  calc
    _ = FiniteRankEnd.trace (⟨π r ∘ₗ (TH.val ∘ₗ A),
        (TH.property.comp_right A).comp_left (π r)⟩ : finiteRankEnd V) := by
      congr 1
      apply Subtype.ext
      change Hecke.integratedAction μ π ha.1 (cosetTest H hH r f) ∘ₗ A = _
      rw [hT]
      rfl
    _ = FiniteRankEnd.trace (⟨(TH.val ∘ₗ A) ∘ₗ π r,
        (TH.property.comp_right A).comp_right (π r)⟩ : finiteRankEnd V) := key
    _ = _ := by
      congr 1

end Langlands.Endoscopy.Tempered
