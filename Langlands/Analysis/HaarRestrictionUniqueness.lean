import Mathlib.MeasureTheory.Group.Prod

/-! # Uniqueness of a locally translation-invariant measure on a region -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- A finite measure supported on a region and invariant under translations
between subsets of that region is proportional to the restriction of a
bi-invariant Haar measure of finite positive mass on the region. -/
def HaarRestrictionUniquenessStatement
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] : Prop :=
  ∀ (μ : Measure G) [SFinite μ] [IsMulRightInvariant μ] [IsInvInvariant μ],
  ∀ (ν : Measure G) [IsFiniteMeasure ν] (U : Set G),
    MeasurableSet U → 0 < μ U → μ U < ∞ → ν.restrict U = ν →
    (∀ (h : G) (T : Set G), MeasurableSet T → T ⊆ U →
      ν (T ∩ (fun x => h⁻¹ * x) ⁻¹' U) = ν (U ∩ (fun y => h * y) ⁻¹' T)) →
    ν = (ν U / μ U) • μ.restrict U

private theorem cross_measure_eq {μ ν : Measure G} [SFinite μ] [SFinite ν]
    [IsMulRightInvariant μ] [IsInvInvariant μ]
    {U T : Set G} (hU : MeasurableSet U) (hT : MeasurableSet T)
    (hcompat : ∀ h : G, ν (T ∩ (fun x => h⁻¹ * x) ⁻¹' U) =
      ν (U ∩ (fun y => h * y) ⁻¹' T)) :
    μ U * ν T = μ T * ν U := by
  let S₁ : Set (G × G) := {p | p.2 ∈ T ∧ p.1⁻¹ * p.2 ∈ U}
  let S₂ : Set (G × G) := {p | p.2 ∈ U ∧ p.1 * p.2 ∈ T}
  have hS₁ : MeasurableSet S₁ := (hT.preimage measurable_snd).inter
    (hU.preimage (measurable_fst.inv.mul measurable_snd))
  have hS₂ : MeasurableSet S₂ := (hU.preimage measurable_snd).inter
    (hT.preimage (measurable_fst.mul measurable_snd))
  have hfib₁ (h : G) : (fun x => (h, x)) ⁻¹' S₁ = T ∩ (fun x => h⁻¹ * x) ⁻¹' U := rfl
  have hfib₂ (h : G) : (fun y => (h, y)) ⁻¹' S₂ = U ∩ (fun y => h * y) ⁻¹' T := rfl
  have hcross : μ.prod ν S₁ = μ.prod ν S₂ := by
    rw [Measure.prod_apply hS₁, Measure.prod_apply hS₂]
    exact lintegral_congr fun h => by rw [hfib₁, hfib₂, hcompat]
  have h₁ : μ.prod ν S₁ = μ U * ν T := by
    rw [Measure.prod_apply_symm hS₁]
    have hsec (x : G) : μ ((fun h => (h, x)) ⁻¹' S₁) = T.indicator (fun _ => μ U) x := by
      by_cases hx : x ∈ T
      · rw [indicator_of_mem hx, show (fun h => (h, x)) ⁻¹' S₁ =
            Inv.inv ⁻¹' ((fun h => h * x) ⁻¹' U) by ext h; simp [S₁, hx],
          measure_preimage_inv, measure_preimage_mul_right]
      · simp [S₁, hx, Set.preimage]
    simp_rw [hsec]
    rw [lintegral_indicator hT, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have h₂ : μ.prod ν S₂ = μ T * ν U := by
    rw [Measure.prod_apply_symm hS₂]
    have hsec (y : G) : μ ((fun h => (h, y)) ⁻¹' S₂) = U.indicator (fun _ => μ T) y := by
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy, show (fun h => (h, y)) ⁻¹' S₂ =
            (fun h => h * y) ⁻¹' T by ext h; simp [S₂, hy], measure_preimage_mul_right]
      · simp [S₂, hy, Set.preimage]
    simp_rw [hsec]
    rw [lintegral_indicator hU, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact h₁.symm.trans (hcross.trans h₂)

theorem haarRestrictionUniqueness : HaarRestrictionUniquenessStatement (G := G) := by
  intro μ _ _ _ ν _ U hU hμ hμtop hsupp hloc
  refine Measure.ext fun t ht => ?_
  let T := t ∩ U
  have hT : MeasurableSet T := ht.inter hU
  have hcross := cross_measure_eq (μ := μ) hU hT (fun h => hloc h T hT inter_subset_right)
  have hν : ν t = ν T := by
    change ν t = ν (t ∩ U)
    conv_lhs => rw [← hsupp, Measure.restrict_apply ht]
  rw [hν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ht]
  change ν T = ν U / μ U * μ T
  calc
    ν T = (μ U * ν T) / μ U := by
      rw [mul_comm, mul_div_assoc, ENNReal.div_self hμ.ne' hμtop.ne, mul_one]
    _ = _ := by rw [hcross, mul_div_assoc, mul_comm]

end Langlands.Analysis
