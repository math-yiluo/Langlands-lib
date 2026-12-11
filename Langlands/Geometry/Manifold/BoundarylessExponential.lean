import Langlands.Analysis.SmoothPicardParameter
import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Geometry.Manifold.BoundarylessOneParameterSubgroup
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The exponential of a real boundaryless Lie group near zero -/

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "φ" => extChartAt I (1 : G)
local notation "o" => φ (1 : G)

private theorem hasMFDerivAt_identityChart_symm :
    HasMFDerivAt 𝓘(ℝ, E) I (φ).symm o (ContinuousLinearMap.id ℝ E) := by
  have h := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := (1 : ℕ∞ω)) (1 : G)
  rw [I.range_eq_univ, contMDiffWithinAt_univ] at h
  have hd := (h.mdifferentiableAt (by simp)).hasMFDerivAt
  rwa [← mfderivWithin_univ, ← I.range_eq_univ, mfderivWithin_range_extChartAt_symm] at hd

variable [FiniteDimensional ℝ E]

private theorem exists_smooth_identityChart_leftInvariantCoefficient :
    ∃ (A : E → E →L[ℝ] E) (r : ℝ), ContDiff ℝ ∞ A ∧ A o = ContinuousLinearMap.id ℝ E ∧
      0 < r ∧ ∀ x ∈ Metric.ball o r, x ∈ (φ).target ∧
        (mfderiv 𝓘(ℝ, E) I (φ).symm x).comp (A x) =
          mfderiv I I (fun g : G => (φ).symm x * g) 1 := by
  let k (p : E × E) := (φ).symm p.1 * (φ).symm p.2
  let U := ((φ).target ×ˢ (φ).target) ∩ k ⁻¹' (φ).source
  let m := mulInIdentityChart (G := G) I
  have ht : IsOpen (φ).target := isOpen_extChartAt_target (1 : G)
  have hsrc : IsOpen (φ).source := isOpen_extChartAt_source (1 : G)
  have ho : o ∈ (φ).target := (φ).map_source (mem_extChartAt_source (I := I) (1 : G))
  have hos : (φ).symm o = 1 := (φ).left_inv (mem_extChartAt_source (I := I) (1 : G))
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (φ).symm (φ).target := contMDiffOn_extChartAt_symm (1 : G)
  have hk : ContMDiffOn 𝓘(ℝ, E × E) I ∞ k ((φ).target ×ˢ (φ).target) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hfst : MapsTo (Prod.fst : E × E → E) ((φ).target ×ˢ (φ).target) (φ).target :=
      fun _ hx => hx.1
    have hsnd : MapsTo (Prod.snd : E × E → E) ((φ).target ×ˢ (φ).target) (φ).target :=
      fun _ hx => hx.2
    exact (hsymm.comp contMDiff_fst.contMDiffOn hfst).mul
      (hsymm.comp contMDiff_snd.contMDiffOn hsnd)
  have hU : IsOpen U := hk.continuousOn.isOpen_inter_preimage (ht.prod ht) hsrc
  have hm : ContDiffOn ℝ ∞ m U := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ φ (φ).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact hc.comp (hk.mono inter_subset_left) inter_subset_right
  let V := (fun x : E => (x, o)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  have hoV : o ∈ V := by
    change (o, o) ∈ ((φ).target ×ˢ (φ).target) ∩ k ⁻¹' (φ).source
    refine ⟨⟨ho, ho⟩, ?_⟩
    simp [k]
  let D (x : E) := (fderiv ℝ m (x, o)).comp (ContinuousLinearMap.inr ℝ E E)
  have hD : ContDiffOn ℝ ∞ D V :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn
      ((hm.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => hx))
  have hd (x : E) (hx : x ∈ V) : HasFDerivAt (fun y => m (x, y)) (D x) o := by
    have h := ((hm.differentiableOn (by simp) (x, o) hx).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt
    exact h.comp o ((hasFDerivAt_const x o).prodMk (hasFDerivAt_id o))
  have hD₀ : D o = ContinuousLinearMap.id ℝ E := by
    apply (hd o hoV).unique
    refine (hasFDerivAt_id o).congr_of_eventuallyEq ?_
    filter_upwards [ht.mem_nhds ho] with y hy
    change φ ((φ).symm o * (φ).symm y) = y
    rw [hos, one_mul, (φ).right_inv hy]
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hoV)
  let bump : ContDiffBump o := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let A (x : E) := bump x • D x
  have hA : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ V
    · exact bump.contDiffAt.smul (hD.contDiffAt (hV.mem_nhds hx))
    · have hnot : x ∉ tsupport bump := by
        rw [bump.tsupport_eq]
        exact fun hx' => hx (hδV (Metric.closedBall_subset_ball (by dsimp [bump]; linarith) hx'))
      refine (contDiffAt_const (c := (0 : E →L[ℝ] E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (f := bump)).isOpen_compl.mem_nhds hnot] with y hy
      exact smul_eq_zero_of_left (notMem_support.mp (fun h => hy (subset_tsupport _ h))) _
  have hsmall : Metric.ball o bump.rIn ⊆ V :=
    (Metric.ball_subset_ball (by dsimp [bump]; linarith)).trans hδV
  have hEq {x : E} (hx : x ∈ Metric.ball o bump.rIn) : A x = D x := by
    change bump x • D x = _
    rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]
  refine ⟨A, bump.rIn, hA, ?_, bump.rIn_pos, fun x hx => ?_⟩
  · rw [hEq (Metric.mem_ball_self bump.rIn_pos), hD₀]
  have hxV := hsmall hx
  have hxT : x ∈ (φ).target := (show (x, o) ∈ U from hxV).1.1
  refine ⟨hxT, ?_⟩
  have hm0 : m (x, o) = x := by
    change φ ((φ).symm x * (φ).symm o) = x
    rw [hos, mul_one, (φ).right_inv hxT]
  have hchart := (hsymm.contMDiffAt (ht.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hchart' : HasMFDerivAt 𝓘(ℝ, E) I (φ).symm (m (x, o))
      (mfderiv 𝓘(ℝ, E) I (φ).symm x) := by rw [hm0]; exact hchart.hasMFDerivAt
  have hl := (mdifferentiableAt_mul_left (I := I) (a := (φ).symm x)
    (b := (φ).symm o)).hasMFDerivAt.comp o (hasMFDerivAt_identityChart_symm (G := G) I)
  rw [hos] at hl
  have hleft : HasMFDerivAt 𝓘(ℝ, E) I (fun y => (φ).symm x * (φ).symm y) o
      (mfderiv I I (fun g : G => (φ).symm x * g) 1) :=
    hl.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hnear : ∀ᶠ y in 𝓝 o, (φ).symm x * (φ).symm y ∈ (φ).source := by
    apply hleft.continuousAt.eventually
    change (φ).source ∈ 𝓝 ((φ).symm x * (φ).symm o)
    rw [hos, mul_one]
    exact hsrc.mem_nhds ((φ).map_target hxT)
  have heq : (fun y => (φ).symm x * (φ).symm y) =ᶠ[𝓝 o] (φ).symm ∘ (fun y => m (x, y)) := by
    filter_upwards [hnear] with y hy
    exact ((φ).left_inv hy).symm
  have h := (hchart'.comp o (hd x hxV).hasMFDerivAt).congr_of_eventuallyEq heq
  rw [hEq hx]
  exact h.mfderiv.symm.trans hleft.mfderiv

variable [CompleteSpace E] [T2Space G]

/-- Evaluate the one-parameter subgroup with initial velocity `v` at time one. -/
def boundarylessExponential (v : E) : G :=
  boundarylessOneParameterSubgroup (I := I) v (Multiplicative.ofAdd 1)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space G] in
private theorem contMDiff_leftInvariantField_one (p : E) :
    ContMDiff I I.tangent 1
      (fun z : G => (⟨z, mulInvariantVectorField (I := I) (G := G) p z⟩ : TangentBundle I G)) := by
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact (contMDiff_mulInvariantVectorField p).of_le (by simp)

private theorem exists_boundarylessExponential_identityChart :
    ∃ f : E → E, f 0 = o ∧ ContDiffAt ℝ ∞ f 0 ∧
      HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ᶠ p in 𝓝 (0 : E), f p ∈ (φ).target ∧ (φ).symm (f p) = boundarylessExponential I p := by
  obtain ⟨A, r, hA, hA₀, hr, hcoef⟩ :=
    exists_smooth_identityChart_leftInvariantCoefficient (G := G) I
  let a : ℝ := -1
  let b : ℝ := 2
  let : Fact (a ≤ b) := ⟨by norm_num [a, b]⟩
  let t₀ : Icc a b := ⟨0, by norm_num [a, b]⟩
  let t₁ : Icc a b := ⟨1, by norm_num [a, b]⟩
  obtain ⟨γ, hγ₀, hγsmooth, hγderiv, hγintegral⟩ :=
    Analysis.exists_contDiffAt_picardSolution hA o t₀
  let f (p : E) := γ p t₁
  have hf₀ : f 0 = o := by rw [show f 0 = γ 0 t₁ from rfl, hγ₀]; rfl
  refine ⟨f, hf₀, ?_, ?_, ?_⟩
  · exact (ContinuousMap.evalCLM ℝ t₁).contDiff.contDiffAt.comp 0 hγsmooth
  · simpa only [t₁, t₀, Subtype.coe_mk, sub_zero, one_smul, hA₀] using hγderiv t₁
  · have hnear : ∀ᶠ p : E in 𝓝 0, dist (γ p) (γ 0) < r :=
      Metric.continuousAt_iff'.mp hγsmooth.continuousAt r hr
    filter_upwards [hnear, hγintegral] with p hp hpic
    have hball (t : Icc a b) : γ p t ∈ Metric.ball o r := by
      have h := (ContinuousMap.dist_apply_le_dist (f := γ p) (g := γ 0) t).trans_lt hp
      rw [hγ₀, ContinuousMap.const_apply] at h
      exact h
    let g : ℝ → G := (φ).symm ∘ ContinuousMap.IccExtendCM (γ p)
    have hg₀ : g 0 = 1 := by
      change (φ).symm (ContinuousMap.IccExtendCM (γ p) (t₀ : ℝ)) = 1
      rw [ContinuousMap.IccExtendCM_of_mem t₀.property, hpic.1]
      exact (φ).left_inv (mem_extChartAt_source (I := I) (1 : G))
    have ht : IsOpen (φ).target := isOpen_extChartAt_target (1 : G)
    have hcurve : IsMIntegralCurveOn g (mulInvariantVectorField (I := I) (G := G) p) (Ioo a b) := by
      intro t htI
      let x := ContinuousMap.IccExtendCM (γ p) t
      have hx : x ∈ Metric.ball o r := by
        change ContinuousMap.IccExtendCM (γ p) t ∈ _
        rw [ContinuousMap.IccExtendCM_of_mem (Ioo_subset_Icc_self htI)]
        exact hball ⟨t, Ioo_subset_Icc_self htI⟩
      have hchart : MDifferentiableAt 𝓘(ℝ, E) I (φ).symm x :=
        ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞ω)) (1 : G)).contMDiffAt
          (ht.mem_nhds (hcoef x hx).1)).mdifferentiableAt (by simp)
      have h := hchart.hasMFDerivAt.comp t (hpic.2 t htI).hasFDerivAt.hasMFDerivAt
      refine h.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun s => ?_)
      let u : ℝ := s
      change (mfderiv 𝓘(ℝ, E) I (φ).symm x) (u • A x p) =
        u • (mfderiv I I (fun z : G => (φ).symm x * z) 1) p
      rw [map_smul]
      congr 1
      exact congrArg (fun L : E →L[ℝ] E => L p) (hcoef x hx).2
    have hsame := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (t₀ := 0) (show (0 : ℝ) ∈ Ioo a b by norm_num [a, b])
      (contMDiff_leftInvariantField_one (G := G) I p) hcurve
      ((isMIntegralCurve_boundarylessOneParameterSubgroup p).isMIntegralCurveOn _)
      (hg₀.trans (boundarylessOneParameterSubgroup p).map_one.symm)
    refine ⟨(hcoef _ (hball t₁)).1, ?_⟩
    have h := hsame (show (1 : ℝ) ∈ Ioo a b by norm_num [a, b])
    change (φ).symm (ContinuousMap.IccExtendCM (γ p) (t₁ : ℝ)) = boundarylessExponential I p at h
    rwa [ContinuousMap.IccExtendCM_of_mem t₁.property] at h

private theorem boundarylessExponential_at_zero_aux :
    boundarylessExponential (G := G) I 0 = 1 ∧
      ContMDiffAt 𝓘(ℝ, E) I ∞ (boundarylessExponential (G := G) I) 0 ∧
      HasMFDerivAt 𝓘(ℝ, E) I (boundarylessExponential (G := G) I) 0
        (ContinuousLinearMap.id ℝ E) := by
  obtain ⟨f, hf₀, hf, hf', hnear⟩ := exists_boundarylessExponential_identityChart (G := G) I
  have hmem : f 0 ∈ (φ).target := hnear.self_of_nhds.1
  have hsymm₀ : (φ).symm o = 1 := (φ).left_inv (mem_extChartAt_source (I := I) (1 : G))
  have heq : boundarylessExponential (G := G) I =ᶠ[𝓝 (0 : E)] (φ).symm ∘ f :=
    hnear.mono fun _ hx => hx.2.symm
  have hφ : ContMDiffAt 𝓘(ℝ, E) I ∞ (φ).symm (f 0) :=
    (contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt
      ((isOpen_extChartAt_target (1 : G)).mem_nhds hmem)
  have hφ' : HasMFDerivAt 𝓘(ℝ, E) I (φ).symm (f 0) (ContinuousLinearMap.id ℝ E) := by
    rw [hf₀]
    exact hasMFDerivAt_identityChart_symm I
  refine ⟨?_, (hφ.comp 0 hf.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
  · simpa only [comp_apply, hf₀, hsymm₀] using heq.self_of_nhds
  · exact ((hφ'.comp 0 hf'.hasMFDerivAt).congr_of_eventuallyEq heq).congr_mfderiv
      (ContinuousLinearMap.ext fun _ => rfl)

@[simp]
theorem boundarylessExponential_zero :
    boundarylessExponential (G := G) I 0 = 1 :=
  (boundarylessExponential_at_zero_aux I).1

/-- The exponential is smooth at the origin of the Lie algebra. -/
theorem contMDiffAt_boundarylessExponential_zero :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (boundarylessExponential (G := G) I) 0 :=
  (boundarylessExponential_at_zero_aux I).2.1

/-- The manifold derivative of the exponential at zero is the identity. -/
theorem hasMFDerivAt_boundarylessExponential_zero :
    HasMFDerivAt 𝓘(ℝ, E) I (boundarylessExponential (G := G) I) 0
      (ContinuousLinearMap.id ℝ E) :=
  (boundarylessExponential_at_zero_aux I).2.2

omit [FiniteDimensional ℝ E] in
private theorem boundarylessExponential_smul (s : ℝ) (v : E) :
    boundarylessExponential (G := G) I (s • v) =
      boundarylessOneParameterSubgroup (I := I) v (Multiplicative.ofAdd s) := by
  let γ (t : ℝ) := boundarylessOneParameterSubgroup (I := I) (G := G) v (Multiplicative.ofAdd t)
  let η (t : ℝ) :=
    boundarylessOneParameterSubgroup (I := I) (G := G) (s • v) (Multiplicative.ofAdd t)
  have hscaled : IsMIntegralCurve (γ ∘ (· * s))
      (mulInvariantVectorField (I := I) (G := G) (s • v)) := by
    rw [mulInvariantVectorField_smul]
    exact (isMIntegralCurve_boundarylessOneParameterSubgroup v).comp_mul s
  have hη : IsMIntegralCurve η (mulInvariantVectorField (I := I) (G := G) (s • v)) :=
    isMIntegralCurve_boundarylessOneParameterSubgroup _
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (contMDiff_leftInvariantField_one (G := G) I (s • v)) hη hscaled (by simp [η, γ])
  simpa only [η, γ, boundarylessExponential, comp_apply, one_mul] using congrFun h 1

omit [FiniteDimensional ℝ E] in
theorem boundarylessExponential_nat_smul (n : ℕ) (v : E) :
    boundarylessExponential (G := G) I ((n : ℝ) • v) = boundarylessExponential I v ^ n := by
  rw [boundarylessExponential_smul]
  change boundarylessOneParameterSubgroup v (Multiplicative.ofAdd (n : ℝ)) =
    boundarylessOneParameterSubgroup v (Multiplicative.ofAdd 1) ^ n
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- The exponential is smooth on the whole Lie algebra. -/
theorem contMDiff_boundarylessExponential :
    ContMDiff 𝓘(ℝ, E) I ∞ (boundarylessExponential (G := G) I) := by
  obtain ⟨f, _, hf, _, hnear⟩ := exists_boundarylessExponential_identityChart (G := G) I
  have heq : boundarylessExponential (G := G) I =ᶠ[𝓝 (0 : E)] (φ).symm ∘ f :=
    hnear.mono fun _ hx => hx.2.symm
  rw [contMDiff_infty]
  intro n
  have hfₙ : ContDiffAt ℝ n f 0 := hf.of_le (by simp)
  have hsmall : ∀ᶠ p in 𝓝 (0 : E),
      ContMDiffAt 𝓘(ℝ, E) I n (boundarylessExponential (G := G) I) p := by
    filter_upwards [hfₙ.eventually (by simp), hnear, heq.eventuallyEq_nhds] with p hp hmem he
    have hφ : ContMDiffAt 𝓘(ℝ, E) I n (φ).symm (f p) :=
      (contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt
        ((isOpen_extChartAt_target (1 : G)).mem_nhds hmem.1)
    exact (hφ.comp p hp.contMDiffAt).congr_of_eventuallyEq he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ / r)
  have hNpos : 0 < (N : ℝ) := (div_nonneg (norm_nonneg _) hr.le).trans_lt hN
  let L : E →L[ℝ] E := (N : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E
  have hLx : L x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(N : ℝ)⁻¹ • x‖ < r
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hNpos).mpr (by simpa only [mul_comm r] using (div_lt_iff₀ hr).mp hN)
  have hpow : ContMDiff I I n (fun g : G => g ^ N) := contMDiff_pow N
  have h := hpow.contMDiffAt.comp x ((hball hLx).comp x L.contDiff.contMDiff.contMDiffAt)
  have hEq : (fun y => boundarylessExponential (G := G) I (L y) ^ N) =
      boundarylessExponential (G := G) I := by
    funext y
    rw [← boundarylessExponential_nat_smul]
    change boundarylessExponential (G := G) I ((N : ℝ) • ((N : ℝ)⁻¹ • y)) =
      boundarylessExponential I y
    rw [smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  exact hEq ▸ h

end Langlands.Geometry.Manifold
