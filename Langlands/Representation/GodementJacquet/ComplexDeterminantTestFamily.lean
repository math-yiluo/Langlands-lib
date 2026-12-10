import Langlands.Analysis.SeveralComplex.CompactParameterEntireContinuation
import Langlands.Analysis.SeveralComplex.HolomorphicIntegralOnBall
import Langlands.Representation.GodementJacquet.ComplexDeterminantContinuation

/-!
# Complex determinant distributions on holomorphic families of tests

A common compact support allows the normalized determinant integral to be
continued jointly in the determinant exponent and the parameter of the test
function.
-/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Matrix.Norms.Operator NNReal SchwartzMap

namespace Langlands.GodementJacquet

open Langlands.Analysis.SeveralComplex
open Langlands.Global.RankinSelbergGlobal.ComplexTateProduct

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def rightHalf : Set ℂ := {z | 0 < z.re}

private theorem isOpen_rightHalf : IsOpen rightHalf :=
  isOpen_lt continuous_const Complex.continuous_re

private def testKernel (Φ : ℂ → Mat → ℂ) (m : ℤ)
    (p : ℂ × ℂ) (X : Mat) : ℂ :=
  Φ p.1 X * additiveWeight m (p.2 + 1) X.det

/-- The determinant integral of a holomorphic smooth test family with a common
compact support has a jointly entire Gamma-normalized continuation. -/
def ComplexDeterminantTestFamilyStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (Matrix (Fin n) (Fin n) ℂ)) [μ.IsAddHaarMeasure]
    (Φ : ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ) (m : ℤ),
    (∀ u, ContDiff ℝ ∞ (Φ u)) →
    Continuous (fun q : ℂ × Matrix (Fin n) (Fin n) ℂ => Φ q.1 q.2) →
    (∀ X, Differentiable ℂ (fun u => Φ u X)) →
    (∃ K : Set (Matrix (Fin n) (Fin n) ℂ), IsCompact K ∧ ∀ u X, X ∉ K → Φ u X = 0) →
    ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ u z, 0 < z.re →
      Integrable (fun X => Φ u X * additiveWeight m (z + 1) X.det) μ ∧
      H (u, z) = (∏ j : Fin n, gammaNormalizer m (z + ((j : ℕ) : ℂ) + 1)) *
        ∫ X, Φ u X * additiveWeight m (z + 1) X.det ∂μ

private theorem norm_testKernel (Φ : ℂ → Mat → ℂ) (m : ℤ)
    (p : ℂ × ℂ) (X : Mat) (hp : p.2 ∈ rightHalf) :
    ‖testKernel Φ m p X‖ = ‖Φ p.1 X‖ * ‖X.det‖ ^ (2 * p.2.re) := by
  have hp' : 0 < p.2.re := hp
  rw [testKernel, norm_mul]
  by_cases hdet : X.det = 0
  · simp [additiveWeight, hdet, Real.zero_rpow (by positivity : 2 * p.2.re ≠ 0)]
  rw [norm_additiveWeight hdet]
  simp only [Complex.add_re, Complex.one_re]
  rw [show 2 * (p.2.re + 1) - 2 = 2 * p.2.re by ring]

private theorem continuousOn_norm_testKernel (Φ : ℂ → Mat → ℂ) (m : ℤ)
    (hΦ : Continuous (fun q : ℂ × Mat => Φ q.1 q.2)) :
    ContinuousOn (fun q : (ℂ × ℂ) × Mat => ‖testKernel Φ m q.1 q.2‖)
      ((univ ×ˢ rightHalf) ×ˢ univ) := by
  have hmap : Continuous (fun q : (ℂ × ℂ) × Mat => (‖q.2.det‖, 2 * q.1.2.re)) := by
    fun_prop
  apply ContinuousOn.congr
    (f := fun q : (ℂ × ℂ) × Mat => ‖Φ q.1.1 q.2‖ * ‖q.2.det‖ ^ (2 * q.1.2.re))
  · intro q hq
    have hz : 0 < q.1.2.re := hq.1.2
    apply ContinuousAt.continuousWithinAt
    have hrpow : ContinuousAt (fun w : ℝ × ℝ => w.1 ^ w.2)
        (‖q.2.det‖, 2 * q.1.2.re) :=
      Real.continuousAt_rpow_of_pos _ (by positivity)
    exact ((hΦ.comp (continuous_fst.fst.prodMk continuous_snd)).norm.continuousAt).mul
      (hrpow.comp (f := fun w : (ℂ × ℂ) × Mat => (‖w.2.det‖, 2 * w.1.2.re))
        (x := q) hmap.continuousAt)
  · exact fun q hq => norm_testKernel Φ m q.1 q.2 hq.1.2

private theorem differentiable_testKernel (Φ : ℂ → Mat → ℂ) (m : ℤ)
    (hΦ : ∀ X, Differentiable ℂ (fun u => Φ u X)) (X : Mat) :
    Differentiable ℂ (fun p => testKernel Φ m p X) := by
  unfold testKernel
  apply ((hΦ X).comp differentiable_fst).mul
  by_cases hdet : X.det = 0
  · simp [additiveWeight, hdet]
  have hnorm : (‖X.det‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdet)
  simp only [additiveWeight, ite_eq_right hdet, Complex.cpow_def_of_ne_zero hnorm]
  fun_prop

private theorem differentiableOn_testIntegral (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (Φ : ℂ → Mat → ℂ) (m : ℤ) (hΦ : Continuous (fun q : ℂ × Mat => Φ q.1 q.2))
    (hdiff : ∀ X, Differentiable ℂ (fun u => Φ u X))
    {K : Set Mat} (hK : IsCompact K) (hzero : ∀ u X, X ∉ K → Φ u X = 0) :
    DifferentiableOn ℂ (fun p => ∫ X, testKernel Φ m p X ∂μ) (univ ×ˢ rightHalf) := by
  intro p hp
  apply DifferentiableAt.differentiableWithinAt
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := (LinearEquiv.finTwoArrow ℂ ℂ).toContinuousLinearEquiv
  let t := e.symm p
  have hopen : IsOpen (e ⁻¹' (univ ×ˢ rightHalf)) :=
    (isOpen_univ.prod isOpen_rightHalf).preimage e.continuous
  have ht : t ∈ e ⁻¹' (univ ×ˢ rightHalf) := by simpa [t] using hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t ht
  have hclosed : closedBall t (r / 2) ⊆ e ⁻¹' (univ ×ˢ rightHalf) :=
    (closedBall_subset_ball (by linarith)).trans hball
  let K' := (e '' closedBall t (r / 2)) ×ˢ K
  have hK' : IsCompact K' := ((isCompact_closedBall t (r / 2)).image e.continuous).prod hK
  have hsub : K' ⊆ ((univ ×ˢ rightHalf) ×ˢ univ) := by
    rintro ⟨q, X⟩ ⟨⟨s, hs, rfl⟩, _⟩
    exact ⟨hclosed hs, mem_univ X⟩
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn
    ((continuousOn_norm_testKernel Φ m hΦ).mono hsub)
  have hb : Integrable (K.indicator fun _ => C) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hderiv : DifferentiableAt ℂ (fun s => ∫ X, testKernel Φ m (e s) X ∂μ) t := by
    apply differentiableAt_integral_of_integrable_bound_on_ball μ
      (ε := r / 2) (f := fun s X => testKernel Φ m (e s) X) (by positivity)
      (fun X => ((differentiable_testKernel Φ m hdiff X).comp e.differentiable).differentiableOn) hb
    intro s hs
    constructor
    · apply Measurable.aestronglyMeasurable
      exact (hΦ.comp (continuous_const.prodMk continuous_id)).measurable.mul
        ((measurable_additiveWeight m ((e s).2 + 1)).comp (by fun_prop))
    · intro X
      by_cases hX : X ∈ K
      · rw [indicator_of_mem hX]
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
          hC (e s, X) ⟨⟨s, ball_subset_closedBall hs, rfl⟩, hX⟩
      · simp [testKernel, indicator_of_notMem hX, hzero _ X hX]
  simpa only [t, Function.comp_def, e.apply_symm_apply] using
    hderiv.comp p e.symm.differentiable.differentiableAt

private theorem eq_of_entireSlices {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hFG : EqOn F G rightHalf) :
    F = G := by
  have h₁ : (1 : ℂ) ∈ rightHalf := by simp [rightHalf]
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) (eventually_of_mem (isOpen_rightHalf.mem_nhds h₁) hFG)

private theorem differentiable_of_entireSlices (F : ℂ × ℂ → ℂ) (H : ℂ → ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (univ ×ˢ rightHalf))
    (hH : ∀ u, Differentiable ℂ (H u))
    (hHF : ∀ u, EqOn (H u) (fun z => F (u, z)) rightHalf) :
    Differentiable ℂ (fun p : ℂ × ℂ => H p.1 p.2) := by
  intro p
  let translate (q : ℂ × ℂ) := (p.1 + q.1, q.2)
  let shift (q : ℂ × ℂ) := (q.1 - p.1, q.2)
  have htrans : Differentiable ℂ translate := by unfold translate; fun_prop
  have hshift : Differentiable ℂ shift := by unfold shift; fun_prop
  obtain ⟨N, hN, hNF⟩ := compactParameterJointEntireContinuation (F ∘ translate) 0
    (hF.comp htrans.differentiableOn (fun q hq => ⟨mem_univ _, hq.2⟩))
    ⟨1, one_pos, fun u _ => ⟨H (p.1 + u), hH _, hHF _⟩⟩
  have hp : shift p ∈ ball 0 (3 / 2 : ℝ) ×ˢ univ := by
    refine ⟨?_, mem_univ _⟩
    simp only [shift, sub_self]
    exact mem_ball_self (by norm_num)
  have ho : IsOpen (ball (0 : ℂ) (3 / 2 : ℝ) ×ˢ (univ : Set ℂ)) :=
    isOpen_ball.prod isOpen_univ
  refine ((hN _ hp).differentiableAt (ho.mem_nhds hp)).comp p hshift.differentiableAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hshift.continuous.continuousAt.eventually_mem (ho.mem_nhds hp)] with q hq
  have hslice : Differentiable ℂ (fun z => N ((shift q).1, z)) := by
    apply differentiableOn_univ.mp
    apply hN.comp (show DifferentiableOn ℂ (fun z => ((shift q).1, z)) univ by fun_prop)
    exact fun z _ => ⟨hq.1, mem_univ z⟩
  have heq : (fun z => N ((shift q).1, z)) = H q.1 := by
    apply eq_of_entireSlices hslice (hH _)
    intro z hz
    rw [hHF _ hz]
    simpa [translate, shift] using hNF (show ((shift q).1, z) ∈ ball 0 (3 / 2 : ℝ) ×ˢ rightHalf
      from ⟨hq.1, hz⟩)
  exact (congrFun heq q.2).symm

theorem complexDeterminantTestFamily : ComplexDeterminantTestFamilyStatement := by
  intro n hn μ _ Φ m hsm hΦ hhol ⟨K, hK, hzero⟩
  let schwartz (u : ℂ) : 𝓢(Matrix (Fin n) (Fin n) ℂ, ℂ) :=
    (HasCompactSupport.intro hK (hzero u)).toSchwartzMap (hsm u)
  choose H hH hvalue using fun u => complexDeterminantContinuation n hn μ (schwartz u) m
  refine ⟨fun p => H p.1 p.2, ?_, fun u z hz => hvalue u z hz⟩
  let F (p : ℂ × ℂ) :=
    (∏ j : Fin n, gammaNormalizer m (p.2 + ((j : ℕ) : ℂ) + 1)) *
      ∫ X, testKernel Φ m p X ∂μ
  refine differentiable_of_entireSlices F H ?_ hH (fun u z hz => (hvalue u z hz).2)
  apply DifferentiableOn.mul ?_ (differentiableOn_testIntegral μ Φ m hΦ hhol hK hzero)
  have hg : Differentiable ℂ (fun z : ℂ => ∏ j : Fin n,
      gammaNormalizer m (z + ((j : ℕ) : ℂ) + 1)) :=
    Differentiable.fun_finsetProd fun j _ =>
      Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)
  exact (hg.comp differentiable_snd).differentiableOn

/-- Multiplication of a smooth compact test by `exp (u * L X)` gives a test
family to which the joint continuation applies. -/
theorem complexDeterminantExponentialTestFamily {μ : Measure Mat} [μ.IsAddHaarMeasure]
    (hn : 0 < n) (Φ L : Mat → ℂ) (m : ℤ)
    (hΦ : ContDiff ℝ ∞ Φ) (hL : ContDiff ℝ ∞ L) (hcomp : HasCompactSupport Φ) :
    ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ u z, 0 < z.re →
      Integrable (fun X => Φ X * Complex.exp (u * L X) * additiveWeight m (z + 1) X.det) μ ∧
      H (u, z) = (∏ j : Fin n, gammaNormalizer m (z + ((j : ℕ) : ℂ) + 1)) *
        ∫ X, Φ X * Complex.exp (u * L X) * additiveWeight m (z + 1) X.det ∂μ := by
  let family (u : ℂ) (X : Mat) := Φ X * Complex.exp (u * L X)
  have hΦc := hΦ.continuous
  have hLc := hL.continuous
  apply complexDeterminantTestFamily n hn μ family m
  · intro u
    unfold family
    fun_prop
  · unfold family
    fun_prop
  · intro X
    unfold family
    fun_prop
  · refine ⟨tsupport Φ, hcomp, fun u X hX => ?_⟩
    simp [family, image_eq_zero_of_notMem_tsupport hX]

end Langlands.GodementJacquet
