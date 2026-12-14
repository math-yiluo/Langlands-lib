import Langlands.Representation.RealReductive.ExponentialHaarPullbackStatement
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Langlands.Analysis.SmoothLinearDeterminant

/-! # Smooth change of variables on exponential domains -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Filter NormedSpace
open scoped ContDiff ENNReal Topology

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

namespace ExponentialPullback

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {H : Subgroup Aˣ} {𝔤 : Submodule ℝ A}
  (h : IsExpLieAlgebra H 𝔤) {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤)

local notation "E" => (Fin d → ℝ)
local notation "B" => b.equivFun.symm.toContinuousLinearEquiv
local notation "Φ" => (h.expG ∘ B)

private theorem smooth_det : ContDiff ℝ ∞ (fun x => (leftJacobian b Φ x).det) := by
  have hF : ContDiff ℝ ∞ (fun x => ((Φ x : Aˣ) : A)) :=
    (contDiff_exp A).comp (𝔤.subtypeL.contDiff.comp (B).contDiff)
  have hi : ContDiff ℝ ∞ (fun x => ((((Φ x)⁻¹ : H) : Aˣ) : A)) := by
    simp only [Function.comp_apply, ← h.expG_neg, h.coe_expG, Submodule.coe_neg]
    exact (contDiff_exp A).comp (𝔤.subtypeL.contDiff.comp (B).contDiff).neg
  have hJ : ContDiff ℝ ∞ (fun x => leftJacobian b Φ x) :=
    contDiff_const.clm_comp (contDiff_const.clm_comp
      (((ContinuousLinearMap.mul ℝ A).contDiff.comp hi).clm_comp (hF.fderiv_right (by simp))))
  exact Langlands.Analysis.contDiff_continuousLinearMap_det.comp hJ

private theorem det_zero : (leftJacobian b Φ 0).det = 1 := by
  let T := 𝔤.subtypeL.comp (B).toContinuousLinearMap
  have hd : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (T 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have hD : HasFDerivAt (fun x => ((Φ x : Aˣ) : A)) T 0 := by
    change HasFDerivAt (exp ∘ T) T 0
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
      hd.comp 0 T.hasFDerivAt
  rw [← LinearMap.det_id (A := ℝ) (M := 𝔤)]
  apply det_leftJacobian_of_eq
  intro x
  rw [leftDeriv_apply]
  change ((((Φ 0)⁻¹ : H) : Aˣ) : A) * fderiv ℝ (fun y => ((Φ y : Aˣ) : A)) 0 x = _
  rw [hD.fderiv]
  simp [T]

private theorem det_ne_zero {U : Set E} (hU : IsOpen U) (L : A → A)
    (hL : ∀ x ∈ U, ContDiffAt ℝ ∞ L ((Φ x : Aˣ) : A) ∧
      L ((Φ x : Aˣ) : A) = (B x : A)) {x : E} (hx : x ∈ U) :
    (leftJacobian b Φ x).det ≠ 0 := by
  let T := 𝔤.subtypeL.comp (B).toContinuousLinearMap
  let F : E → A := fun y => ((Φ y : Aˣ) : A)
  have hF : DifferentiableAt ℝ F x :=
    ((contDiff_exp A (n := 1)).comp T.contDiff).differentiable one_ne_zero x
  have he : L ∘ F =ᶠ[𝓝 x] T := (hU.eventually_mem hx).mono fun y hy => (hL y hy).2
  have hc : (fderiv ℝ L (F x)).comp (fderiv ℝ F x) = T := by
    rw [← fderiv_comp x ((hL x hx).1.differentiableAt (by simp)) hF, he.fderiv_eq, T.fderiv]
  have hj : Function.Injective (leftJacobian b Φ x) := by
    intro y z hyz
    have heq := congrArg (fun w : E => (b.equivFun.symm w : A)) hyz
    rw [h.coe_leftJacobian b (Ψ := Φ) hF, h.coe_leftJacobian b (Ψ := Φ) hF] at heq
    have heq' : fderiv ℝ F x y = fderiv ℝ F x z := by
      simpa only [Subgroup.coe_inv, Units.mul_inv_cancel_left] using
        congrArg (fun a : A => ((Φ x : Aˣ) : A) * a) heq
    apply (B).injective
    apply Subtype.ext
    change T y = T z
    rw [← hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, heq']
  exact (LinearEquiv.ofBijective (leftJacobian b Φ x).toLinearMap
    ⟨hj, LinearMap.surjective_of_injective hj⟩).isUnit_det'.ne_zero

private theorem open_image {U : Set E} (hU : IsOpen U)
    (hne : ∀ x ∈ U, (leftJacobian b Φ x).det ≠ 0) : IsOpen (Φ '' U) := by
  have hF : ContDiff ℝ 1 (fun x => ((Φ x : Aˣ) : A)) :=
    (contDiff_exp A).comp (𝔤.subtypeL.contDiff.comp (B).contDiff)
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, heq⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b («Φ» := Φ) hF (hne x hx)
  have ho := e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  rw [(heq.mono inter_subset_right).image_eq] at ho
  exact mem_of_superset (ho.mem_nhds (mem_image_of_mem Φ ⟨hx, he⟩)) (image_mono inter_subset_left)

private theorem patch {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (F : E → M) {U : Set E} (hU : IsOpen U) (hf : Measurable F)
    (hi : InjOn F U) (ho : ∀ W ⊆ U, IsOpen W → IsOpen (F '' W)) (δ : E → ℝ)
    (hloc : ∀ x ∈ U, ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsChartDensity μ F W δ) :
    μ.restrict (F '' U) = ((volume.restrict U).withDensity fun x => ENNReal.ofReal (δ x)).map F := by
  choose W hs hw hx hd using fun x : U => hloc x x.property
  obtain ⟨s, hsct, hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover W hw
    (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  have he : F '' U = ⋃ i ∈ s, F '' W i := by
    refine (congrArg (fun S => F '' S) (subset_antisymm hcov (iUnion₂_subset fun i _ => hs i))).trans ?_
    simp only [image_iUnion]
  let ν := ((volume.restrict U).withDensity fun x => ENNReal.ofReal (δ x)).map F
  have hr (V : Set E) (hv : V ⊆ U) (hop : IsOpen V) : ν.restrict (F '' V) =
      ((volume.restrict V).withDensity fun x => ENNReal.ofReal (δ x)).map F := by
    have hm := (ho V hv hop).measurableSet
    have ha : F ⁻¹' (F '' V) ∩ U = V := by
      refine subset_antisymm ?_ (subset_inter (subset_preimage_image F V) hv)
      rintro x ⟨⟨y, hy, heq⟩, hu⟩
      exact hi (hv hy) hu heq ▸ hy
    unfold ν
    rw [Measure.restrict_map hf hm, restrict_withDensity (hf hm),
      Measure.restrict_restrict (hf hm), ha]
  change μ.restrict (F '' U) = ν
  calc
    _ = ν.restrict (F '' U) := by
      rw [he, restrict_biUnion_congr hsct]
      intro i _
      rw [hr _ (hs i) (hw i)]
      exact (hd i).restrict_image_eq_map (hw i).measurableSet (hi.mono (hs i)) hf
    _ = ν := hr U Subset.rfl hU

include b in
private theorem formula (V : Set 𝔤) (hV : IsOpen V) (L : A → A)
    (hL : ∀ X ∈ V, ContDiffAt ℝ ∞ L (exp (X : A)) ∧ L (exp (X : A)) = (X : A)) :
    IsOpen (h.expG '' V) ∧
    ∀ [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace H] [BorelSpace H]
      (μ : Measure H) [μ.IsHaarMeasure],
      ∃ (σ : Measure 𝔤) (_ : σ.IsAddHaarMeasure) (j : 𝔤 → ℝ),
        ContDiffOn ℝ ∞ j V ∧ j 0 = 1 ∧
        ∀ f : H → ℂ, Continuous f →
          (∫ g in h.expG '' V, f g ∂μ) = ∫ X in V, (j X : ℂ) * f (h.expG X) ∂σ := by
  let U := B ⁻¹' V
  have hU : IsOpen U := hV.preimage (B).continuous
  have hn : ∀ x ∈ U, (leftJacobian b Φ x).det ≠ 0 :=
    fun _ hx => det_ne_zero h b hU L (fun x hy => hL (B x) hy) hx
  have hi : InjOn Φ U := by
    intro x hx y hy he
    apply (B).injective
    apply Subtype.ext
    have he' : exp (B x : A) = exp (B y : A) := congrArg (fun z : H => ((z : Aˣ) : A)) he
    exact (hL _ hx).2.symm.trans ((congrArg L he').trans (hL _ hy).2)
  have ho : ∀ W ⊆ U, IsOpen W → IsOpen (Φ '' W) :=
    fun _ hs hw => open_image h b hw (fun x hx => hn x (hs hx))
  have he : Φ '' U = h.expG '' V := by
    rw [image_comp, image_preimage_eq _ (B).surjective]
  rw [← he]
  refine ⟨ho U Subset.rfl hU, ?_⟩
  intro _ _ _ _ μ _
  obtain ⟨κ, hκ, hchart⟩ := h.exists_isChartDensity_leftJacobian μ b
  let J : E → ℝ := fun x => |(leftJacobian b Φ x).det|
  have hJ : Continuous J := (smooth_det h b).continuous.abs
  let δ : E → ℝ := fun x => κ * J x
  have hδ : Continuous δ := continuous_const.mul hJ
  have hF : ContDiff ℝ 1 (fun x => ((Φ x : Aˣ) : A)) :=
    (contDiff_exp A).comp (𝔤.subtypeL.contDiff.comp (B).contDiff)
  have hm : Measurable Φ := (h.continuous_expG.comp (B).continuous).measurable
  have hμ := patch μ Φ hU hm hi ho δ (hchart Φ U hU hF.contDiffOn)
  let ν : Measure E := ENNReal.ofReal κ • volume
  have : ν.IsAddHaarMeasure := IsAddHaarMeasure.smul volume (ENNReal.ofReal_pos.mpr hκ).ne'
    ENNReal.ofReal_ne_top
  let j : 𝔤 → ℝ := J ∘ (B).symm
  refine ⟨ν.map B, (B).isAddHaarMeasure_map ν, j, ?_, ?_, ?_⟩
  · have hs : ContDiffOn ℝ ∞ J U := by
      intro x hx
      have ha : ContDiffAt ℝ ∞ (fun r : ℝ => |r|) (leftJacobian b Φ x).det :=
        contDiffAt_abs (hn x hx)
      exact (ha.comp x (smooth_det h b).contDiffAt).contDiffWithinAt
    exact hs.comp (B).symm.contDiff.contDiffOn (fun X hX => by
      change B ((B).symm X) ∈ V
      rwa [ContinuousLinearEquiv.apply_symm_apply])
  · simp only [j, Function.comp_apply, map_zero, J, det_zero, abs_one]
  · intro f hf
    have hj : Continuous j := hJ.comp (B).symm.continuous
    have hg : Continuous (fun X => (j X : ℂ) * f (h.expG X)) :=
      (Complex.continuous_ofReal.comp hj).mul (hf.comp h.continuous_expG)
    rw [hμ, integral_map hm.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hδ.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      setIntegral_map hV.measurableSet hg.aestronglyMeasurable (B).continuous.measurable.aemeasurable]
    unfold ν
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hκ.le, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpos : 0 ≤ δ x := mul_nonneg hκ.le (abs_nonneg _)
    dsimp only
    rw [ENNReal.toReal_ofReal hpos]
    simp only [δ, j, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, mul_smul,
      Complex.real_smul]

end ExponentialPullback

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- Haar integration on the full exponential domain of a smooth ambient left inverse. -/
theorem exponentialHaarPullback
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : ExponentialHaarPullbackStatement R := by
  intro h₀ V hV _ L hL
  let e : R.zeroGroup ≃ₜ* R.toUnits.range :=
    { toFun := fun g => R.rangeEquiv (g : G)
      invFun := fun g => ⟨R.rangeEquiv.symm g, by rw [h₀]; trivial⟩
      left_inv := fun g => Subtype.ext (R.rangeEquiv.symm_apply_apply _)
      right_inv := fun g => R.rangeEquiv.apply_symm_apply _
      map_mul' := fun g g' => map_mul R.rangeEquiv (g : G) (g' : G)
      continuous_toFun := R.rangeEquiv.continuous.comp continuous_subtype_val
      continuous_invFun := R.rangeEquiv.symm.continuous.subtype_mk (fun _ => by rw [h₀]; trivial) }
  let H := R.isExpLieAlgebra
  have he (X : R.lieAlgebra) : e.symm (H.expG X) = R.fullExp h₀ X := rfl
  have heV : e ⁻¹' (H.expG '' V) = R.fullExp h₀ '' V := by
    change e.toHomeomorph ⁻¹' (H.expG '' V) = _
    rw [← e.toHomeomorph.image_symm, ← image_comp]
    rfl
  have hL' (X : R.lieAlgebra) (hx : X ∈ V) : ContDiffAt ℝ ∞ L (exp (X : A)) ∧
      L (exp (X : A)) = (X : A) := by
    rw [← R.coe_toUnits_exp]
    exact hL X hx
  obtain ⟨ho, hformula⟩ := ExponentialPullback.formula H (Module.finBasis ℝ R.lieAlgebra.toSubmodule)
    V hV L hL'
  refine ⟨heV ▸ ho.preimage e.continuous, ?_⟩
  intro _ _ μ _
  let : MeasurableSpace R.toUnits.range := borel _
  let : BorelSpace R.toUnits.range := ⟨rfl⟩
  obtain ⟨σ, hσ, j, hj, hj0, hint⟩ := hformula (μ.map e)
  refine ⟨σ, hσ, j, hj, hj0, ?_⟩
  intro f hf _ hs
  have htest := hint (f ∘ e.symm) (hf.comp e.symm.continuous)
  rw [setIntegral_map (f := f ∘ e.symm) (g := e) ho.measurableSet
    (hf.comp e.symm.continuous).aestronglyMeasurable
    e.continuous.measurable.aemeasurable, heV] at htest
  simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply, he] at htest
  refine Eq.trans ?_ htest
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun g hg => Classical.byContradiction fun hn => hg (hs (subset_tsupport f hn)))).symm

end Langlands.RealReductive
