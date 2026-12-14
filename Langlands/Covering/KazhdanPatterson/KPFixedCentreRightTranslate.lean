import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelInsertion

/-! # Right translation of central tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPTraceCentralTest

open MeasureTheory Set Langlands.Analysis
open scoped Pointwise CompactlySupported

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] {Γ : Subgroup G} (t : KPTraceCentralTest Γ)
  {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (η : Measure X) [IsFiniteMeasureOnCompacts η] (j : C(X, G)) (a : C_c(X, ℂ))
local notation "Z" => Subgroup.center G

/-- Average right translates of the representative without changing its central data. -/
def rightTranslate : KPTraceCentralTest Γ :=
  let b : C_c(G, ℂ) := ⟨⟨t.f ∘ Inv.inv, t.continuous.comp continuous_inv⟩,
    t.compact.comp_homeomorph (Homeomorph.inv G)⟩
  let c := compactlySupportedLeftTranslateAverage η ⟨fun x => (j x)⁻¹, j.continuous.inv⟩ a b
  { t with f := c ∘ Inv.inv, continuous := c.continuous.comp continuous_inv,
           compact := c.hasCompactSupport.comp_homeomorph (Homeomorph.inv G) }

omit [T2Space G] in
theorem rightTranslate_apply (g : G) : (t.rightTranslate η j a).f g =
    ∫ x, a x * t.f (g * (j x)⁻¹) ∂η := by
  change (∫ x, a x * t.f (((j x)⁻¹)⁻¹ * g⁻¹)⁻¹ ∂η) = _
  simp only [mul_inv_rev, inv_inv]

private def conjFamily (g : G) : C(X, G) :=
  ⟨fun x => g * j x * g⁻¹, (continuous_const.mul j.continuous).mul_const _⟩

omit [MeasurableSpace G] [MeasurableSpace X] [BorelSpace X] [T2Space G] in
private theorem conjFamily_inv_mul (g : G) (x : X) :
    (conjFamily j g x)⁻¹ * g = g * (j x)⁻¹ := by
  change (g * j x * g⁻¹)⁻¹ * g = _
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

omit [T2Space G] in
private theorem rightTranslate_center (g : G) (z : Z) :
    (t.rightTranslate η j a).f (z.val * g) = (t.translate η (conjFamily j g) a).f (z.val * g) := by
  rw [rightTranslate_apply]
  change _ = ∫ x, a x * t.f ((conjFamily j g x)⁻¹ * (z.val * g)) ∂η
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [← mul_assoc (conjFamily j g x)⁻¹, Subgroup.mem_center_iff.mp z.property,
    mul_assoc, mul_assoc, conjFamily_inv_mul]

variable [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [SecondCountableTopology X] [SFinite η]

theorem rightTranslate_full (g : G) : (t.rightTranslate η j a).full g =
    ∫ x, a x * t.full (g * (j x)⁻¹) ∂η := by
  have h := t.translate_full η (conjFamily j g) a g
  simp only [conjFamily_inv_mul] at h
  refine Eq.trans ?_ h
  unfold full centerAverage
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg (fun c : ℂ => c * (t.ω z : ℂ)) (t.rightTranslate_center η j a g z)

theorem rightTranslate_cut (g : G) : (t.rightTranslate η j a).cut g =
    ∫ x, a x * t.cut (g * (j x)⁻¹) ∂η := by
  have h := t.translate_cut η (conjFamily j g) a g
  simp only [conjFamily_inv_mul] at h
  refine Eq.trans ?_ h
  unfold cut kpTraceCutoffAverage
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg (fun c : ℂ => t.w z * (c * (t.ω z : ℂ))) (t.rightTranslate_center η j a g z)

theorem rightTranslate_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (R : G →* (E →L[ℂ] E))
    (hc : ∀ y, Continuous fun g => R g y) (y : E) :
    (∫ g, (t.rightTranslate η j a).cut g • R g y ∂dg) =
      ∫ x, a x • (∫ g, t.cut g • R g (R (j x) y) ∂dg) ∂η := by
  let := t.finite
  obtain ⟨ht, hs⟩ := kpTraceCutoffAverage_compact (Γ.subgroupOf Z) (Z).subtype t.ω t.μ
    continuous_subtype_val t.continuous_char t.cutoff t.continuous t.compact
  let F (x : X) (g : G) : E := (a x * t.cut (g * (j x)⁻¹)) • R g y
  have hF : Continuous (Function.uncurry F) :=
    ((a.continuous.comp continuous_fst).mul
      (ht.comp (continuous_snd.mul (j.continuous.comp continuous_fst).inv))).smul
      ((hc y).comp continuous_snd)
  have hs' : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (a.hasCompactSupport.prod (hs.isCompact.mul (a.hasCompactSupport.image j.continuous)))
    rintro ⟨x,g⟩ hg
    have ha : a x ≠ 0 := fun h => hg (by simp [F, h])
    have hb : t.cut (g * (j x)⁻¹) ≠ 0 := fun h => hg (by simp [F, h])
    exact ⟨subset_closure ha, _, subset_closure hb, j x, ⟨x, subset_closure ha, rfl⟩,
      inv_mul_cancel_right _ _⟩
  calc
    _ = ∫ g, (∫ x, F x g ∂η) ∂dg := by
      simp only [rightTranslate_cut, F, ← integral_smul_const]
    _ = ∫ x, (∫ g, F x g ∂dg) ∂η := (integral_integral_swap_of_hasCompactSupport hF hs').symm
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      rw [← integral_mul_right_eq_self (F x) (j x), ← integral_smul]
      simp only [F, mul_inv_cancel_right, map_mul, mul_apply_eq_comp, smul_smul]

end Langlands.KazhdanPatterson.KPTraceCentralTest
