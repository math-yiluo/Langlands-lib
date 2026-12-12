import Langlands.Analysis.HolomorphicSystemSolutions
import Langlands.Analysis.HolomorphicSystemStraightPath
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Analysis.SeveralComplex.RealSliceIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Holomorphic extension of a real solution of a linear system -/

noncomputable section

set_option autoImplicit false

open Set Filter Metric
open scoped BigOperators Topology unitInterval

namespace Langlands.Analysis

universe u

variable {ι : Type u}

/-- Real coordinates regarded as complex coordinates. -/
def realCoordinateInclusion : (ι → ℝ) →L[ℝ] ι → ℂ :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp]
theorem realCoordinateInclusion_apply (x : ι → ℝ) (i : ι) :
    realCoordinateInclusion x i = (x i : ℂ) :=
  rfl

variable [Fintype ι] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem eqOn_zero_of_coordinateInclusion [FiniteDimensional ℂ E]
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hc : IsPreconnected U)
    {a : ι → ℝ} (ha : realCoordinateInclusion a ∈ U)
    {G : (ι → ℂ) → E} (hG : AnalyticOnNhd ℂ G U)
    (hreal : ∀ x : ι → ℝ, realCoordinateInclusion x ∈ U → G (realCoordinateInclusion x) = 0) :
    EqOn G 0 U := by
  let e := Fintype.equivFin ι
  let Q : (Fin (Fintype.card ι) → ℂ) ≃L[ℂ] (ι → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ e).toContinuousLinearEquiv
  let up (w : Fin (Fintype.card ι) → ℂ) := (-Complex.I) • Q w + realCoordinateInclusion a
  let down (z : ι → ℂ) := Complex.I • Q.symm (z - realCoordinateInclusion a)
  have hup₀ : up 0 = realCoordinateInclusion a := by simp [up]
  have hdown₀ : down (realCoordinateInclusion a) = 0 := by simp [down]
  have hdown : Continuous down :=
    (continuous_const (y := Complex.I)).smul
      (Q.symm.continuous.comp (continuous_id.sub (continuous_const (y := realCoordinateInclusion a))))
  have hundo (z : ι → ℂ) : up (down z) = z := by
    simp [up, down, smul_smul, Complex.I_mul_I]
  have hup : Differentiable ℂ up := by
    exact (Q.differentiable.const_smul (-Complex.I)).add_const (realCoordinateInclusion a)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage hup.continuous).mem_nhds (show up 0 ∈ U by rwa [hup₀]))
  have hslice (x : Fin (Fintype.card ι) → ℝ) :
      up (SeveralComplex.realSlice 0 x) = realCoordinateInclusion (a + fun j => x (e j)) := by
    funext j
    change (-Complex.I) * (0 + Complex.I * (x (e j) : ℂ)) + (a j : ℂ) =
      ((a j + x (e j) : ℝ) : ℂ)
    rw [zero_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_add,
      add_comm]
  let b := Module.finBasis ℂ E
  have hz (w : Fin (Fintype.card ι) → ℂ) (hw : w ∈ ball 0 r) : G (up w) = 0 := by
    apply b.repr.injective
    ext j
    let l : E →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
    have hdiff : DifferentiableOn ℂ (fun w => l (G (up w))) (ball 0 r) :=
      l.differentiable.comp_differentiableOn (hG.differentiableOn.comp hup.differentiableOn hball)
    have hzero := SeveralComplex.eqOn_zero_of_realSlice hdiff hr (fun x hx => by
      have hx' : SeveralComplex.realSlice 0 x ∈ ball 0 r := by
        rwa [mem_ball, SeveralComplex.dist_realSlice]
      have hu := hball hx'
      change up (SeveralComplex.realSlice 0 x) ∈ U at hu
      rw [hslice] at hu ⊢
      rw [hreal _ hu, map_zero])
    rw [map_zero, Finsupp.zero_apply]
    exact hzero hw
  have hnear : down ⁻¹' ball 0 r ∈ 𝓝 (realCoordinateInclusion a) :=
    (isOpen_ball.preimage hdown).mem_nhds
      (by simpa only [mem_preimage, hdown₀] using Metric.mem_ball_self hr)
  apply hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ha
  filter_upwards [hnear] with z hmem
  exact (hundo z) ▸ hz (down z) hmem

/-- Two analytic functions on a preconnected open coordinate domain that
agree on its real slice agree everywhere in the domain. -/
theorem eqOn_of_realCoordinateInclusion [FiniteDimensional ℂ E]
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hc : IsPreconnected U)
    {a : ι → ℝ} (ha : realCoordinateInclusion a ∈ U)
    {F G : (ι → ℂ) → E} (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (hreal : ∀ x : ι → ℝ, realCoordinateInclusion x ∈ U →
      F (realCoordinateInclusion x) = G (realCoordinateInclusion x)) :
    EqOn F G U := by
  have hzero := eqOn_zero_of_coordinateInclusion hU hc ha (hF.sub hG)
    (fun x hx => sub_eq_zero.mpr (hreal x hx))
  exact fun z hz => sub_eq_zero.mp (hzero (x := z) hz)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

private theorem realPath_eq_linearPathSolution (B : C(I, E →L[ℂ] E)) (g : ℝ → E)
    (h : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), HasDerivAt g (B ⟨t, ht⟩ (g t)) t) :
    linearPathSolution B (g 0) 1 = g 1 := by
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := fun t ht =>
    (h t ht).continuousAt.continuousWithinAt
  let f : C(I, E) := ⟨fun t => g t, hg.comp_continuous continuous_subtype_val Subtype.property⟩
  have heq : f = linearPathSolution B (g 0) := (eq_linearPathSolution_iff B (g 0) f).2 (by
    ext t
    change g t = g 0 + linearPathIntegral B f t
    rw [linearPathIntegral_apply]
    have hc : Continuous (fun s : ℝ => IccExtend zero_le_one B s (IccExtend zero_le_one f s)) :=
      B.continuous.Icc_extend'.clm_apply f.continuous.Icc_extend'
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (hg.mono (Icc_subset_Icc_right t.property.2)) (fun s hs => by
        have hs' := Icc_subset_Icc_right t.property.2 (Ioo_subset_Icc_self hs)
        rw [IccExtend_of_mem zero_le_one B hs', IccExtend_of_mem zero_le_one f hs']
        exact h s hs')
      (hc.intervalIntegrable 0 t)
    rw [hint]
    abel)
  exact (congrArg (fun p : C(I, E) => p 1) heq).symm

variable {U : Set (ι → ℂ)} {A : ι → (ι → ℂ) → E →L[ℂ] E}

/-- A solution on the real slice extends to the holomorphic system on a convex open domain
containing a real base point. The coefficient matrices need no separate integrability
hypothesis for extension of this solution. -/
theorem exists_holomorphicSystemSolution_of_real [FiniteDimensional ℂ E]
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hA : ∀ i, DifferentiableOn ℂ (A i) U)
    {a : ι → ℝ} (ha : realCoordinateInclusion a ∈ U)
    {f : (ι → ℝ) → E}
    (hf : ∀ x : ι → ℝ, realCoordinateInclusion x ∈ U →
      HasFDerivAt f (((systemDerivative A (realCoordinateInclusion x) (f x)).restrictScalars ℝ).comp
        realCoordinateInclusion) x) :
    ∃ F ∈ holomorphicSystemSolutions A U,
      ∀ x : ι → ℝ, realCoordinateInclusion x ∈ U → F (realCoordinateInclusion x) = f x := by
  classical
  have hAn (i : ι) := SeveralComplex.analyticOnNhd_of_differentiableOn hU (hA i)
  let B := straightSystemPath hconv ha (fun i => (hAn i).continuousOn)
  let F (z : ι → ℂ) := linearPathSolution (B z) (f a) 1
  have hF : DifferentiableOn ℂ F U := differentiableOn_straightSystemEndpoint hU hconv ha hAn (f a)
  have hmatch (x : ι → ℝ) (hx : realCoordinateInclusion x ∈ U) :
      F (realCoordinateInclusion x) = f x := by
    let s (t : ℝ) := t • (x - a) + a
    have hs (t : ℝ) :
        realCoordinateInclusion (s t) =
          t • (realCoordinateInclusion x - realCoordinateInclusion a) + realCoordinateInclusion a := by
      simp [s, map_add, map_sub, map_smul]
    have hz (t : ℝ) (ht : t ∈ Icc 0 1) : realCoordinateInclusion (s t) ∈ U := by
      rw [hs, ← AffineMap.lineMap_apply_module']
      exact hconv.lineMap_mem ha hx ht
    have hode (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivAt (fun r : ℝ => f (s r)) (B (realCoordinateInclusion x) ⟨t, ht⟩ (f (s t))) t := by
      have hline : HasDerivAt s (x - a) t :=
        by simpa [s] using ((hasDerivAt_id t).smul_const (x - a)).add_const a
      have hder := (hf (s t) (hz t ht)).comp_hasDerivAt t hline
      have hd : B (realCoordinateInclusion x) ⟨t, ht⟩ (f (s t)) =
          systemDerivative A (realCoordinateInclusion (s t)) (f (s t))
            (realCoordinateInclusion (x - a)) := by
        dsimp only [B]
        rw [straightSystemPath_apply hconv ha _ hx, ← hs t, systemDerivative_apply]
        simp only [sum_apply, smul_apply, map_sub, Pi.sub_apply]
      rw [hd]
      exact hder
    simpa [F, s] using realPath_eq_linearPathSolution (B (realCoordinateInclusion x)) (f ∘ s) hode
  have hreal (x : ι → ℝ) (hx : realCoordinateInclusion x ∈ U) :
      ((fderiv ℂ F (realCoordinateInclusion x)).restrictScalars ℝ).comp realCoordinateInclusion =
        ((systemDerivative A (realCoordinateInclusion x) (f x)).restrictScalars ℝ).comp
          realCoordinateInclusion := by
    have hFn := (hF.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.restrictScalars ℝ
    have hcomp := hFn.comp x (realCoordinateInclusion.hasFDerivAt (x := x))
    have hnear : realCoordinateInclusion ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage realCoordinateInclusion.continuous).mem_nhds hx
    have hevent : f =ᶠ[𝓝 x] F ∘ realCoordinateInclusion :=
      Filter.mem_of_superset hnear fun y hy => (hmatch y hy).symm
    exact (hcomp.congr_of_eventuallyEq hevent).unique (hf x hx)
  have hbasis (i : ι) {z : ι → ℂ} (hz : z ∈ U) :
      fderiv ℂ F z (Pi.single i 1) = A i z (F z) := by
    let G (w : ι → ℂ) := fderiv ℂ F w (Pi.single i 1) - A i w (F w)
    have hGn : AnalyticOnNhd ℂ G U := by
      apply SeveralComplex.analyticOnNhd_of_differentiableOn hU
      have hFd := (SeveralComplex.analyticOnNhd_of_differentiableOn hU hF).fderiv_of_isOpen hU
      exact (hFd.differentiableOn.clm_apply (differentiableOn_const (Pi.single i 1))).sub
        ((hA i).clm_apply hF)
    have hGreal (x : ι → ℝ) (hx : realCoordinateInclusion x ∈ U) :
        G (realCoordinateInclusion x) = 0 := by
      have h := DFunLike.congr_fun (hreal x hx) (Pi.single i (1 : ℝ))
      have hsingle : realCoordinateInclusion (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
        ext j
        by_cases hij : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne hij]
      simpa only [G, sub_eq_zero, hmatch x hx, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', hsingle, systemDerivative_apply,
        Fintype.sum_single_smul, one_smul] using h
    have hzero := eqOn_zero_of_coordinateInclusion hU hconv.isPreconnected ha hGn hGreal hz
    exact sub_eq_zero.mp hzero
  refine ⟨F, ?_, hmatch⟩
  intro z hz
  change HasFDerivAt F (systemDerivative A z (F z)) z
  have hfd : fderiv ℂ F z = systemDerivative A z (F z) := by
    apply ContinuousLinearMap.ext
    intro v
    calc
      fderiv ℂ F z v = ∑ i, fderiv ℂ F z (Pi.single i (v i)) := by
        rw [← map_sum, Finset.univ_sum_single]
      _ = systemDerivative A z (F z) v := by
        rw [systemDerivative_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : Pi.single i (v i) = v i • Pi.single i (1 : ℂ) := by
          simpa using Pi.single_smul' i (v i) (1 : ℂ)
        rw [hi, map_smul, hbasis i hz]
  rw [← hfd]
  exact (hF.differentiableAt (hU.mem_nhds hz)).hasFDerivAt

end Langlands.Analysis
