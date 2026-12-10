import Langlands.Representation.Archimedean.CoverSchwartzConvolution
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Compact left averages of local cutoffs -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Function MeasureTheory Set Filter Langlands.Archimedean Langlands.Analysis
open scoped CompactlySupported ContDiff Pointwise Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "a" => (fun g : E => ((R.toUnits (p g)) : 𝔸))
local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "Γ" => coverLeftRightOneParameter R p

private def translatedMixedDerivative (f : 𝔸 → ℂ) : List Dir → 𝔸 × 𝔸 → ℂ
  | [] => fun z => f (z.1 * z.2)
  | i :: w => fun z =>
      fderiv ℝ (translatedMixedDerivative f w) z (0, R.ambientOrbitDirection i z.2)

private theorem contDiff_translatedMixedDerivative {f : 𝔸 → ℂ} (hf : ContDiff ℝ ∞ f)
    (w : List Dir) : ContDiff ℝ ∞ (translatedMixedDerivative R f w) := by
  induction w with
  | nil => exact hf.comp (contDiff_fst.mul contDiff_snd)
  | cons i w ih =>
      have hdir : ContDiff ℝ ∞ (fun z : 𝔸 × 𝔸 => R.ambientOrbitDirection i z.2) := by
        cases i with
        | inl X => exact contDiff_const.mul contDiff_snd
        | inr X => exact contDiff_snd.mul contDiff_const
      exact (ih.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hdir)

private theorem tsupport_translatedMixedDerivative_subset (f : 𝔸 → ℂ) (w : List Dir) :
    tsupport (translatedMixedDerivative R f w) ⊆
      (fun z : 𝔸 × 𝔸 => z.1 * z.2) ⁻¹' tsupport f := by
  have hclosed : IsClosed ((fun z : 𝔸 × 𝔸 => z.1 * z.2) ⁻¹' tsupport f) :=
    isClosed_closure.preimage (continuous_fst.mul continuous_snd)
  induction w with
  | nil =>
      exact closure_minimal
        (fun _ hz => subset_tsupport f (show f _ ≠ 0 from hz)) hclosed
  | cons i w ih =>
      apply closure_minimal _ hclosed
      intro z hz
      by_contra hn
      have he : translatedMixedDerivative R f w =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hn) fun _ hx =>
          image_eq_zero_of_notMem_tsupport (fun h => hx (ih h))
      exact hz (by simp [translatedMixedDerivative, he.fderiv_eq])

variable {X : Type*} [TopologicalSpace X] (j : C(X, E))
  {U C : Set E} {f : 𝔸 → ℂ}

local notation "q" => (fun x : X × E => (j (Prod.fst x))⁻¹ * Prod.snd x)

private def translatedLocalDerivative (w : List Dir) : X × E → ℂ :=
  (q ⁻¹' U).indicator
    (fun x => translatedMixedDerivative R f w (a ((j x.1)⁻¹), a x.2))

omit [IsTopologicalGroup E] in
private theorem translatedLocalDerivative_eq_zero (w : List Dir)
    (hs : U ∩ a ⁻¹' tsupport f ⊆ C) {x : X × E} (hx : (j x.1)⁻¹ * x.2 ∉ C) :
    translatedLocalDerivative R p j (U := U) (f := f) w x = 0 := by
  by_cases hu : (j x.1)⁻¹ * x.2 ∈ U
  · rw [translatedLocalDerivative, indicator_of_mem (show x ∈ q ⁻¹' U from hu)]
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have ha := tsupport_translatedMixedDerivative_subset R f w h
    exact hx (hs ⟨hu, by simpa only [mem_preimage, map_mul, Units.val_mul] using ha⟩)
  · exact indicator_of_notMem (show x ∉ q ⁻¹' U from hu) _

include hp in
private theorem continuous_translatedLocalDerivative (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (hs : U ∩ a ⁻¹' tsupport f ⊆ C) (hf : ContDiff ℝ ∞ f) (w : List Dir) :
    Continuous (translatedLocalDerivative R p j (U := U) (f := f) w) := by
  have hq : Continuous (fun x : X × E => (j x.1)⁻¹ * x.2) :=
    (j.continuous.comp continuous_fst).inv.mul continuous_snd
  have ha : Continuous a :=
    Units.continuous_val.comp (R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous)
  have hproc := ((contDiff_translatedMixedDerivative R hf w).continuous.comp
    ((ha.comp (j.continuous.comp continuous_fst).inv).prodMk (ha.comp continuous_snd)))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (j x.1)⁻¹ * x.2 ∈ U
  · exact hproc.continuousAt.congr
      (Filter.mem_of_superset ((hU.preimage hq).mem_nhds hx)
        fun _ hy => (indicator_of_mem hy _).symm)
  · exact continuousAt_const.congr
      (Filter.mem_of_superset ((hC.isOpen_compl.preimage hq).mem_nhds (fun h => hx (hCU h)))
        fun _ hy => (translatedLocalDerivative_eq_zero R p j w hs hy).symm)

include hp in
private theorem hasDerivAt_translatedLocalDerivative (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (hs : U ∩ a ⁻¹' tsupport f ⊆ C) (hf : ContDiff ℝ ∞ f)
    (k : X) (i : Dir) (w : List Dir) (z : E × E) :
    HasDerivAt
      (fun t : ℝ => translatedLocalDerivative R p j (U := U) (f := f) w
        (k, R.coverOrbitCurve p i z t))
      (translatedLocalDerivative R p j (U := U) (f := f) (i :: w) (k, z.1⁻¹ * z.2)) 0 := by
  let c := R.coverOrbitCurve p i z
  let g := z.1⁻¹ * z.2
  have h₀ : c 0 = g := R.coverOrbitCurve_zero p i z
  have hc : Continuous (fun t => (j k)⁻¹ * c t) :=
    continuous_const.mul (R.continuous_coverOrbitCurve p hp i z)
  change HasDerivAt
    (fun t => translatedLocalDerivative R p j (U := U) (f := f) w (k, c t))
    (translatedLocalDerivative R p j (U := U) (f := f) (i :: w) (k, g)) 0
  by_cases hg : (j k)⁻¹ * g ∈ U
  · have hU' : ∀ᶠ t in 𝓝 (0 : ℝ), (j k)⁻¹ * c t ∈ U :=
      hc.continuousAt (by rw [h₀]; exact hU.mem_nhds hg)
    let b : ℝ → 𝔸 × 𝔸 := fun t => (a ((j k)⁻¹), a (c t))
    have hb : HasDerivAt b (0, R.ambientOrbitDirection i (a g)) 0 :=
      (hasDerivAt_const _ _).prodMk (R.hasDerivAt_project_coverOrbitCurve p hp i z)
    have hF : HasFDerivAt (translatedMixedDerivative R f w)
        (fderiv ℝ (translatedMixedDerivative R f w) (a ((j k)⁻¹), a g)) (b 0) := by
      change HasFDerivAt _ _ (a ((j k)⁻¹), a (c 0))
      rw [h₀]
      exact ((contDiff_translatedMixedDerivative R hf w).differentiable (by simp) _).hasFDerivAt
    rw [show translatedLocalDerivative R p j (U := U) (f := f) (i :: w) (k, g) =
      translatedMixedDerivative R f (i :: w) (a ((j k)⁻¹), a g) from
      indicator_of_mem (show (k, g) ∈ q ⁻¹' U from hg) _]
    apply (hF.comp_hasDerivAt 0 hb).congr_of_eventuallyEq
    filter_upwards [hU'] with t ht
    exact indicator_of_mem (show (k, c t) ∈ q ⁻¹' U from ht) _
  · have hgC : (j k)⁻¹ * g ∉ C := fun h => hg (hCU h)
    have hC' : ∀ᶠ t in 𝓝 (0 : ℝ), (j k)⁻¹ * c t ∉ C :=
      hc.continuousAt (by rw [h₀]; exact hC.isOpen_compl.mem_nhds hgC)
    rw [translatedLocalDerivative_eq_zero R p j (i :: w) hs (x := (k, g)) hgC]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq
      (hC'.mono fun _ ht => translatedLocalDerivative_eq_zero R p j w hs ht)

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (η : Measure X) [IsFiniteMeasure η] [T2Space E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

include hp in
/-- A compact weighted family of left translates of an ambient smooth
cutoff gives a Schwartz function on the finite central cover. -/
theorem compactAverage_coverLocalTest_mem_schwartz (wgt : C_c(X, ℂ)) (b : C_c(E, ℂ))
    (hb : (b : E → ℂ) = R.coverLocalTest p U f)
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hs : U ∩ a ⁻¹' tsupport f ⊆ C) (hf : ContDiff ℝ ∞ f) :
    (compactlySupportedLeftTranslateAverage η j wgt b : E → ℂ) ∈ CoverSchwartzSpace R p μ := by
  let Q := translatedLocalDerivative R p j (U := U) (f := f)
  have hQ (w : List Dir) : Continuous (Q w) :=
    continuous_translatedLocalDerivative R p hp j hU hC.isClosed hCU hs hf w
  let B (w : List Dir) (g : E) := ∫ k, wgt k * Q w (k, g) ∂η
  let D (w : List Dir) (z : E × E) := B w (z.1⁻¹ * z.2)
  have hB (w : List Dir) : Continuous (B w) := by
    let F : C(E × X, ℂ) := ⟨fun gk => Q w (gk.2, gk.1),
      (hQ w).comp (continuous_snd.prodMk continuous_fst)⟩
    have he (g : E) : B w g =
        compactWeightedIntegral η (wgt : C(X, ℂ)) (ContinuousMap.curry F g) := by
      simp only [B, compactWeightedIntegral_apply]
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => mul_comm (wgt k) (Q w (k, g)))
    rw [show B w = (fun g => compactWeightedIntegral η (wgt : C(X, ℂ))
      (ContinuousMap.curry F g)) from funext he]
    exact (compactWeightedIntegral η (wgt : C(X, ℂ))).continuous.comp
      (ContinuousMap.curry F).continuous
  refine ⟨D, ?_, fun w => (hB w).comp (continuous_fst.inv.mul continuous_snd), ?_, ?_⟩
  · funext z
    apply integral_congr_ae
    filter_upwards with k
    change wgt k * Q [] (k, z.1⁻¹ * z.2) = wgt k * b ((j k)⁻¹ * (z.1⁻¹ * z.2))
    rw [congr_fun hb]
    simp only [Q, translatedLocalDerivative, translatedMixedDerivative, coverLocalTest]
    by_cases h : (j k)⁻¹ * (z.1⁻¹ * z.2) ∈ U
    · rw [indicator_of_mem (show (k, z.1⁻¹ * z.2) ∈ q ⁻¹' U from h), indicator_of_mem h]
      simp only [Function.comp_apply, map_mul, Units.val_mul]
    · rw [indicator_of_notMem (show (k, z.1⁻¹ * z.2) ∉ q ⁻¹' U from h), indicator_of_notMem h]
  · intro i w z
    let c : ℝ → E × E := fun t => z * Γ i (Multiplicative.ofAdd t)
    have hc : Continuous c := continuous_const.mul (R.continuous_coverLeftRightOneParameter p hp i)
    have hcont (w' : List Dir) : Continuous (fun tk : ℝ × X =>
        wgt tk.2 * Q w' (tk.2, (c tk.1).1⁻¹ * (c tk.1).2)) :=
      (wgt.continuous.comp continuous_snd).mul
        ((hQ w').comp (continuous_snd.prodMk ((hc.fst.inv.mul hc.snd).comp continuous_fst)))
    have hd (k : X) (z' : E × E) : HasDerivAt
        (fun s : ℝ => Q w (k, (z' * Γ i (Multiplicative.ofAdd s)).1⁻¹ *
          (z' * Γ i (Multiplicative.ofAdd s)).2))
        (Q (i :: w) (k, z'.1⁻¹ * z'.2)) 0 :=
      hasDerivAt_translatedLocalDerivative R p hp j hU hC.isClosed hCU hs hf k i w z'
    have h := hasDerivAt_integral_of_compact_support η isCompact_univ (hcont w)
      (hcont (i :: w)) (fun _ _ _ hk => (hk (mem_univ _)).elim)
      (fun _ hk => (hk (mem_univ _)).elim)
      (fun t _ k => (R.hasDerivAt_coverOrbit_at p i
        (D := fun z' => Q w (k, z'.1⁻¹ * z'.2))
        (D' := fun z' => Q (i :: w) (k, z'.1⁻¹ * z'.2)) (hd k) z t).const_mul (wgt k))
    have h₀c : c 0 = z := by
      have he : Multiplicative.ofAdd (0 : ℝ) = 1 := rfl
      simp [c, he]
    change HasDerivAt (fun t => D w (c t)) (D (i :: w) (c 0)) 0 at h
    rwa [h₀c] at h
  · intro w m
    let S := (j '' (univ : Set X)) * C
    have hS : IsCompact S := (isCompact_univ.image j.continuous).mul hC
    have hBc : HasCompactSupport (B w) := by
      apply HasCompactSupport.of_support_subset_isCompact hS
      intro g hg
      by_contra hn
      apply hg
      apply integral_eq_zero_of_ae
      filter_upwards with k
      have hk : (j k)⁻¹ * g ∉ C := fun h =>
        hn ⟨j k, ⟨k, mem_univ k, rfl⟩, (j k)⁻¹ * g, h, mul_inv_cancel_left _ _⟩
      change wgt k * Q w (k, g) = 0
      rw [show Q w (k, g) = 0 from translatedLocalDerivative_eq_zero R p j w hs hk, mul_zero]
    have hscale : Continuous (fun g => (coverAlgebraicScale R p g : ℂ) ^ m) :=
      (Complex.continuous_ofReal.comp (R.continuous_coverAlgebraicScale p hp)).pow m
    apply memLp_one_iff_integrable.mpr
    change Integrable (fun g => (coverAlgebraicScale R p g : ℂ) ^ m * B w (1⁻¹ * g)) μ
    simp only [inv_one, one_mul]
    exact (hscale.mul (hB w)).integrable_of_hasCompactSupport hBc.mul_left

/-- The compact weighted left average of a local cutoff, as a value of the
cover Schwartz space. -/
def coverSchwartzLocalTestAverage (wgt : C_c(X, ℂ)) (b : C_c(E, ℂ))
    (hb : (b : E → ℂ) = R.coverLocalTest p U f)
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hs : U ∩ a ⁻¹' tsupport f ⊆ C) (hf : ContDiff ℝ ∞ f) : CoverSchwartzSpace R p μ :=
  ⟨compactlySupportedLeftTranslateAverage η j wgt b,
    R.compactAverage_coverLocalTest_mem_schwartz p hp j η μ wgt b hb hU hC hCU hs hf⟩

end Langlands.RealReductive.RealReductiveGroup
