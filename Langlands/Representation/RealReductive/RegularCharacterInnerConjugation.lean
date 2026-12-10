import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Analysis.OperatorTraceProof

/-! # Inner conjugation on the zero-group slice -/

noncomputable section

set_option autoImplicit false

open Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private def zeroGroupConj (a : R.zeroGroup) : R.zeroGroup ≃ₜ R.zeroGroup :=
  (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)

@[simp] private theorem zeroGroupConj_apply (a x : R.zeroGroup) :
    R.zeroGroupConj a x = a * x * a⁻¹ :=
  rfl

private theorem measurePreserving_zeroGroupConj (hR : R.IsInnerType) (a : R.zeroGroup)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] : MeasurePreserving (R.zeroGroupConj a) μ μ := by
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hR μ
  exact (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)

private def conjugateTestFunction (hR : R.IsInnerType) (a : R.zeroGroup)
    {η : R.splitComponent →* ℂˣ} (f : TestFunction R η) : TestFunction R η := by
  refine ⟨fun g => f.val ((a : G) * g * (a : G)⁻¹), (mem_testFunction R).mpr ?_⟩
  obtain ⟨hs, hc, hη⟩ := (mem_testFunction R).mp f.property
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  let := R.lieGroup ∞
  refine ⟨hs.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const), ?_, ?_⟩
  · exact hc.comp_homeomorph (R.zeroGroupConj a)
  · intro s g
    have he : (a : G) * ((s : G) * g) * (a : G)⁻¹ =
        (s : G) * ((a : G) * g * (a : G)⁻¹) := by
      simp only [← mul_assoc, ← R.splitComponent_commute hR s (a : G)]
    rw [he, hη]

private theorem integratedOperator_conjugateTestFunction (hR : R.IsInnerType)
    (a : R.zeroGroup) (π : HilbertRepresentation.{v, w} G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] {η : R.splitComponent →* ℂˣ}
    (f : TestFunction R η) :
    integratedOperator π μ f =
      ((π.action (a : G)).comp (integratedOperator π μ (R.conjugateTestFunction hR a f))).comp
        (π.action (a : G)⁻¹) := by
  ext x : 1
  let f' := R.conjugateTestFunction hR a f
  let F (g : R.zeroGroup) := f.val (g : G) • π.action (g : G) x
  let H (g : R.zeroGroup) := f'.val (g : G) • π.action (g : G) (π.action (a : G)⁻¹ x)
  have hFH : F ∘ R.zeroGroupConj a = fun g => π.action (a : G) (H g) := by
    funext g
    change f.val ((a : G) * (g : G) * (a : G)⁻¹) • π.action ((a : G) * (g : G) * (a : G)⁻¹) x =
      π.action (a : G) (f.val ((a : G) * (g : G) * (a : G)⁻¹) •
        π.action (g : G) (π.action (a : G)⁻¹ x))
    rw [map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, mul_assoc]
  have he := (R.measurePreserving_zeroGroupConj hR a μ).integral_comp
    (R.zeroGroupConj a).measurableEmbedding F
  change (∫ g, (F ∘ R.zeroGroupConj a) g ∂μ) = ∫ g, F g ∂μ at he
  rw [hFH, (π.action (a : G)).integral_comp_comm (integrable_testFunction_action π μ f' _)] at he
  simpa only [integratedOperator_apply, ContinuousLinearMap.comp_apply] using he.symm

/-- Inverse conjugation pulls a regular character on the zero group back to a regular character
of the same representation with the same Haar measure. -/
theorem isRegularCharacterFunction_innerConj (hR : R.IsInnerType) (a : R.zeroGroup)
    {π : HilbertRepresentation.{v, w} G} {η : R.splitComponent →* ℂˣ}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [IsHaarMeasure μ] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction π η μ Θ) :
    IsRegularCharacterFunction π η μ (fun g => Θ (a⁻¹ * g * a)) := by
  have hcont : ContinuousOn (fun g => Θ (R.zeroGroupConj a⁻¹ g))
      {g : R.zeroGroup | R.IsRegular (g : G)} := by
    refine hΘ.1.comp (R.zeroGroupConj a⁻¹).continuous.continuousOn ?_
    intro g hg
    change R.IsRegular ((a : G)⁻¹ * (g : G) * ((a : G)⁻¹)⁻¹)
    exact (R.isRegular_conjugate_iff (a : G)⁻¹ (g : G)).mpr hg
  have hp := R.measurePreserving_zeroGroupConj hR a μ
  have he := (R.zeroGroupConj a).measurableEmbedding
  have hchange (f : TestFunction R η) :
      (fun g : R.zeroGroup => f.val (g : G) * Θ (a⁻¹ * g * a)) ∘ R.zeroGroupConj a =
        fun g : R.zeroGroup => (R.conjugateTestFunction hR a f).val (g : G) * Θ g := by
    funext g
    change f.val ((R.zeroGroupConj a g : R.zeroGroup) : G) * Θ (a⁻¹ * (a * g * a⁻¹) * a) =
      f.val ((R.zeroGroupConj a g : R.zeroGroup) : G) * Θ g
    congr 2
    group
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zeroGroupConj_apply, inv_inv] using hcont
  · intro f hf
    have hi := hΘ.2.1 _ (R.conjugateTestFunction hR a ⟨f, hf⟩).property
    rw [← hchange ⟨f, hf⟩] at hi
    exact (hp.integrable_comp_emb he).mp hi
  · intro f hf
    let f₀ : TestFunction R η := ⟨f, hf⟩
    let f' := R.conjugateTestFunction hR a f₀
    let Φ (g : R.zeroGroup) := f (g : G) * Θ (a⁻¹ * g * a)
    have htrace := hΘ.2.2 _ f'.property
    obtain ⟨ht, ht'⟩ := (hasTraceOn_iff_integratedOperator π μ f' _).mp htrace
    have hcyc := operatorTraceCyclicity π.Space π.Space (integratedOperator π μ f')
      (π.action (a : G)) (π.action (a : G)⁻¹) ht
    have hid : (π.action (a : G)⁻¹).comp (π.action (a : G)) =
        ContinuousLinearMap.id ℂ π.Space := by
      ext x : 1
      change π.action (a : G)⁻¹ (π.action (a : G) x) = x
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hint := hp.integral_comp he Φ
    change (∫ g, (Φ ∘ R.zeroGroupConj a) g ∂μ) = ∫ g, Φ g ∂μ at hint
    rw [show Φ ∘ R.zeroGroupConj a = fun g : R.zeroGroup => f'.val (g : G) * Θ g
      from hchange f₀] at hint
    apply (hasTraceOn_iff_integratedOperator π μ f₀ _).mpr
    rw [R.integratedOperator_conjugateTestFunction hR a π μ f₀]
    refine ⟨hcyc.1, ?_⟩
    simpa only [hid, ContinuousLinearMap.comp_id, ht', hint] using hcyc.2.2

/-- The data of a discrete series of a regular parameter transport to a conjugate compact Cartan
without changing the representation or the measure. -/
theorem isDiscreteSeriesOfParameter_cartanConj (hR : R.IsInnerType)
    {𝔱 𝔱' : LieSubalgebra ℝ R.lieAlgebra} {a : R.zeroGroup}
    (ha : R.conjSubalgebra (a : G) 𝔱 = 𝔱') (h𝔱' : R.IsCompactCartan 𝔱')
    {lam : 𝔱 →ₗ[ℝ] ℂ} {π : HilbertRepresentation.{v, w} G}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π) :
    R.IsDiscreteSeriesOfParameter 𝔱' (R.cartanConjForms ha lam) μ π := by
  obtain ⟨_, hHC, hreg, hμ, hirr, hds, η, Θ, hΘ, hformula⟩ := hπ
  let := hμ
  exact ⟨h𝔱', R.isHarishChandraParameter_cartanConjForms ha h𝔱'.2 hHC,
    R.isRegularParameter_cartanConjForms ha h𝔱'.2 hreg, hμ, hirr, hds,
    η, fun g => Θ (a⁻¹ * g * a), R.isRegularCharacterFunction_innerConj hR a hΘ,
    R.isDiscreteSeriesCharacterFormula_cartanConj ha h𝔱'.2 hformula⟩

end Langlands.RealReductive.RealReductiveGroup
