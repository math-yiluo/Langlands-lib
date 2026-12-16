import Langlands.Global.GeneralLinearResidualDatumBlockContinuation
import Langlands.Global.GeneralLinearResidualDatumGroupedJoin

/-! # The continued Weyl sum on singleton planes -/
noncomputable section
open NumberField MeasureTheory Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

variable {F : Type} [Field F] [NumberField F]
namespace DatumGramContour
variable {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- The whole translated integrand in independent block variables. -/
def blockSum (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (y z : Y) (s : Z) : ℂ :=
  ∑ i, C.laplaceWeight f i s * g i s * weylHeightTest (C.weylOrder hc i) y z s

variable {C} {φ : AdelicGL F (a + 1) → ℂ} {f : (Fin b → ℝ) → ℂ}
    {g : Fin C.l → (Fin b → ℂ) → ℂ}

theorem RegularAt.mono {R A : ℝ} {σ : Fin C.m → ℝ} (h : C.RegularAt A σ) (hR : R ≤ A) :
    C.RegularAt R σ := fun α hα => hR.trans_lt (h α hα)

/-- One regularity threshold suffices for the entire sum. -/
theorem exists_blockSum_initial (hb : 0 < b) (hg : ∀ i, C.HasBlockContinuation φ i (g i)) :
    ∃ R : ℝ, ∀ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) →
      ∀ f : Y → ℂ, (∀ i, Integrable (C.initialPlaneKernel φ f u i)) →
      (datumSingletonChart d hb).groupedEntry u (C.blockSum hc f g) =
        ∑ i, (datumSingletonChart d hb).planeEntry u (C.weylOrder hc i)
          (C.initialPlaneKernel φ f u i) := by
  choose R hR using fun i => (hg i).2.2 hb
  obtain ⟨A, hA⟩ := (Set.finite_range R).bddAbove
  refine ⟨A, fun u hu f hi => ?_⟩
  apply (datumSingletonChart d hb).groupedPlanePairing_eq_sum Finset.univ u (C.weylOrder hc)
    (C.initialPlaneKernel φ f u) (fun i _ => hi i)
  intro y z
  filter_upwards with v
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := hu.mono (hA ⟨i, rfl⟩)
  rw [hR i u hr v, C.initialPlaneKernel_weighted hb]
  rfl

theorem HasBlockContinuation.imaginary_plane {i : Fin C.l} {G : Z → ℂ}
    (h : C.HasBlockContinuation φ i G) (hb : 0 < b) :
    IsPolynomiallyBoundedCoefficient (fun v => G ((datumSingletonChart d hb).planeParameter 0 v)) := by
  obtain ⟨D, hD, hm⟩ := h.1
  obtain ⟨A, hA⟩ := h.2.1
  let p := (datumSingletonChart d hb).planeParameter 0
  have him (v) : ∃ x : Y, p v = fun j => (x j : ℂ) * Complex.I := by
    obtain ⟨x, rfl⟩ := (datumSingletonEquiv d).surjective v
    exact ⟨x.val, by simp [p, datumSingletonChart_parameter, datumCentrePoint, funext_iff]⟩
  have hcont : ContinuousOn G D := (hm.2.2.1 (ContinuousLinearMap.id ℂ ℂ)).continuousOn
  have hp : Continuous (G ∘ p) := hcont.comp_continuous
    ((datumSingletonChart d hb).continuous_planeParameter 0) (by
      intro v
      obtain ⟨x, hx⟩ := him v
      exact hx.symm ▸ hD x)
  refine ⟨hp.measurable, A, 0, (norm_nonneg _).trans (hA 0), fun v => ?_⟩
  obtain ⟨x, hx⟩ := him v
  change ‖G (p v)‖ ≤ _
  rw [hx, pow_zero, mul_one]
  exact hA x

/-- The pure imaginary plane already gives an element of the interval Gram span. -/
theorem blockSum_zero_mem {A : Prop} (hb : 0 < b) (hA : b = 1 → A)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ∀ i, C.HasBlockContinuation φ i (g i)) :
    (datumSingletonChart d hb).groupedEntry 0 (C.blockSum hc f g) ∈ intervalGramSpan b A := by
  let D := datumSingletonChart d hb
  let K := fun i => C.weightedPlaneKernel i D f 0 (fun v => g i (D.planeParameter 0 v))
  refine D.groupedPlanePairing_zero_mem hA Finset.univ (C.weylOrder hc) K ?_
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
  intro i _
  obtain ⟨hm, M, N, hM, hN⟩ := (hg i).imaginary_plane hb
  exact C.integrable_weightedPlaneKernel hf hs i D (HeightIntervalChart.datumSingletonChart_matches d hb)
    0 hm.aestronglyMeasurable hM N hN

end DatumGramContour

variable (F) [CompactSpace (AdeleQuotient F)]

/-- It suffices to control the difference between a regular and an imaginary
plane for the continued sum. -/
theorem HasHigherDatumContourExpansion.of_blockSum {a : ℕ}
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
        (g : Fin C.l → (Fin b → ℂ) → ℂ), (∀ i, C.HasBlockContinuation φ i (g i)) →
      ∀ R : ℝ, ∃ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) ∧
        (datumSingletonChart d (by omega)).groupedEntry u (C.blockSum hc f g) -
        (datumSingletonChart d (by omega)).groupedEntry 0 (C.blockSum hc f g) ∈
          intervalGramSpan b (HasCommonDatumClass F S)) :
    HasHigherDatumContourExpansion F a := by
  apply HasHigherDatumContourExpansion.of_initialPlanes
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc R
  choose g hg using C.exists_blockContinuation hS hφ
  have hb' : 0 < b := by omega
  obtain ⟨R', hR'⟩ := C.exists_blockSum_initial hc hb' hg
  obtain ⟨u, hu, hdiff⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc g hg (max R R')
  refine ⟨u, hu.mono (le_max_left R R'),
    fun hi => ?_⟩
  rw [← hR' u (hu.mono (le_max_right R R')) f hi]
  exact (Submodule.sub_mem_iff_left _ (C.blockSum_zero_mem hc hb' (by omega) hf hs hg)).mp hdiff

end Langlands.Global.GeneralLinearResidual
