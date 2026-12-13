import Langlands.Analysis.RankOneNullChart
import Langlands.Representation.Archimedean.AdjointSliceInfinitesimalInvariance
import Langlands.HarmonicAnalysis.Distribution.BoxDistributionFactorization

/-! # Distribution descent in the positive null orbit chart -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory TopologicalSpace Module
open scoped ContDiff Distributions
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "O" => Fin 2 → ℝ
local notation "V" => Fin 3 → ℝ
local notation "P" => (Z × ℝ) × O

/-- Rearrange the base and orbit coordinates into central and triple coordinates. -/
def rankOneNullOrbitModel (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] : ((Z × ℝ) × O) ≃L[ℝ] (Z × V) :=
  let e : ((Z × ℝ) × O) ≃ₗ[ℝ] (Z × V) :=
    { toFun := fun p => (p.1.1, ![p.2 0, p.1.2, p.2 1])
      invFun := fun p => ((p.1, p.2 1), ![p.2 0, p.2 2])
      left_inv := fun p => Prod.ext rfl (by funext j; fin_cases j <;> rfl)
      right_inv := fun p => Prod.ext rfl (by funext j; fin_cases j <;> rfl)
      map_add' := fun p q => Prod.ext rfl (by funext j; fin_cases j <;> rfl)
      map_smul' := fun c p => Prod.ext rfl (by funext j; fin_cases j <;> rfl) }
  e.toContinuousLinearEquiv

private def nullChartProduct (Z : Type*) [NormedAddCommGroup Z] :
    OpenPartialHomeomorph (Z × V) (Z × V) :=
  (Homeomorph.refl Z).toOpenPartialHomeomorph.prod rankOneNullChart

/-- In the chosen coordinates, use `q=uv+y²` and retain `u,y` as the
orbit coordinates. Restrict the target to the distribution domain. -/
def rankOneNullOrbitChart (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) : OpenPartialHomeomorph P E :=
  (((rankOneNullOrbitModel Z).toHomeomorph.transOpenPartialHomeomorph
    (nullChartProduct Z)).transHomeomorph A.toHomeomorph).trans
      (OpenPartialHomeomorph.ofSet Ω Ω.isOpen)

theorem rankOneNullOrbitChart_apply (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) (p : P) :
    rankOneNullOrbitChart A Ω p = A (p.1.1, ![p.2 0, (p.1.2 - (p.2 1)^2) / p.2 0, p.2 1]) :=
  rfl

theorem mem_rankOneNullOrbitChart_source (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) (p : P) :
    p ∈ (rankOneNullOrbitChart A Ω).source ↔ 0 < p.2 0 ∧ rankOneNullOrbitChart A Ω p ∈ Ω := by
  simp [rankOneNullOrbitChart, nullChartProduct, rankOneNullOrbitModel]

theorem rankOneNullOrbitChart_target_subset (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) :
    (rankOneNullOrbitChart A Ω).target ⊆ Ω := by
  rw [rankOneNullOrbitChart, OpenPartialHomeomorph.trans_target]
  exact inter_subset_left

theorem contDiffOn_rankOneNullOrbitChart (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) :
    ContDiffOn ℝ ∞ (rankOneNullOrbitChart A Ω) (rankOneNullOrbitChart A Ω).source := by
  let J := rankOneNullOrbitModel Z
  have h : ContDiffOn ℝ ∞ (Prod.map (id : Z → Z) rankOneNullChart)
      (Set.univ ×ˢ rankOneNullChart.source) :=
    contDiff_id.contDiffOn.prodMap contDiffOn_rankOneNullChart
  apply A.contDiff.comp_contDiffOn (h.comp J.contDiff.contDiffOn ?_)
  intro p hp
  exact ⟨mem_univ _, (mem_rankOneNullOrbitChart_source A Ω p).mp hp |>.1⟩

theorem contDiff_rankOneNullOrbitChart_symm (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) :
    ContDiff ℝ ∞ (rankOneNullOrbitChart A Ω).symm :=
  (rankOneNullOrbitModel Z).symm.contDiff.comp
    ((contDiff_id.prodMap contDiff_rankOneNullChart_symm).comp A.symm.contDiff)

private theorem fderiv_rankOneNullOrbitChart
    (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E) {p : P} (hu : 0 < p.2 0) :
    let J := rankOneNullOrbitModel Z
    fderiv ℝ (rankOneNullOrbitChart A Ω) p = A.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ Z).prodMap (fderiv ℝ rankOneNullChart (J p).2)).comp
        J.toContinuousLinearMap) := by
  intro J
  have hp : (J p).2 ∈ rankOneNullChart.source := hu
  have hd := (contDiffOn_rankOneNullChart.contDiffAt
    (rankOneNullChart.open_source.mem_nhds hp)).differentiableAt (by simp)
  have h := (ContinuousLinearMap.id ℝ Z).hasFDerivAt.prodMap (J p) hd.hasFDerivAt
  exact (A.toContinuousLinearMap.hasFDerivAt.comp p
    (h.comp p J.toContinuousLinearMap.hasFDerivAt)).fderiv

theorem rankOneNullOrbitChart_absJacobian (A : (Z × V) ≃L[ℝ] E) (Ω : Opens E)
    {p : P} (hu : 0 < p.2 0) :
    chartAbsJacobian ((rankOneNullOrbitModel Z).trans A) (rankOneNullOrbitChart A Ω) p =
      (p.2 0)⁻¹ := by
  let J := rankOneNullOrbitModel Z
  let D := (ContinuousLinearMap.id ℝ Z).prodMap (fderiv ℝ rankOneNullChart (J p).2)
  rw [chartAbsJacobian, fderiv_rankOneNullOrbitChart A Ω hu, ContinuousLinearMap.det]
  change |LinearMap.det (((J.trans A).symm.toLinearEquiv.toLinearMap).comp
    (A.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp J.toLinearEquiv.toLinearMap)))| = _
  have he : (((J.trans A).symm.toLinearEquiv.toLinearMap).comp
      (A.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp J.toLinearEquiv.toLinearMap))) =
        J.toLinearEquiv.symm.conj D.toLinearMap := by
    apply LinearMap.ext
    intro t
    change (J.trans A).symm (A (D (J t))) = J.symm (D (J t))
    simp
  rw [he, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  change |LinearMap.det (LinearMap.prodMap (LinearMap.id : Z →ₗ[ℝ] Z)
      (fderiv ℝ rankOneNullChart (J p).2).toLinearMap)| = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← ContinuousLinearMap.det,
    det_fderiv_rankOneNullChart hu.ne']
  exact abs_of_pos (inv_pos.mpr hu)

variable {A : (Z × V) ≃L[ℝ] E} {Ω : Opens E}
  {ρ : E →L[ℝ] E →L[ℝ] E} {D : 𝓓'(Ω, ℂ)}
  {H F : E}

private theorem rankOneNullOrbitChart_lift
    (hH : ∀ (z : Z) (u v y : ℝ), ρ H (A (z, ![u, v, y])) = A (0, ![2 * u, -2 * v, 0]))
    (hF : ∀ (z : Z) (u v y : ℝ), ρ F (A (z, ![u, v, y])) = A (0, ![0, 2 * y, -u]))
    {p : P} (hu : 0 < p.2 0) (t : O) :
    fderiv ℝ (rankOneNullOrbitChart A Ω) p (0, t) =
      ρ ((t 0 / (2 * p.2 0)) • H - (t 1 / p.2 0) • F) (rankOneNullOrbitChart A Ω p) := by
  rw [fderiv_rankOneNullOrbitChart A Ω hu]
  change A (0, fderiv ℝ rankOneNullChart ![p.2 0, p.1.2, p.2 1] ![t 0, 0, t 1]) = _
  have hu' : (![p.2 0, p.1.2, p.2 1] : V) 0 ≠ 0 := hu.ne'
  rw [fderiv_rankOneNullChart_apply hu', rankOneNullOrbitChart_apply,
    map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply, hH, hF,
    ← map_smul, ← map_smul, ← map_sub]
  apply congrArg (⇑A)
  refine Prod.ext (by simp) ?_
  funext j
  fin_cases j <;> simp [smul_eq_mul] <;> field_simp [hu.ne']
  ring

local notation "e" => rankOneNullOrbitChart A Ω
local notation "J" => ContinuousLinearEquiv.trans (rankOneNullOrbitModel Z) A

variable [FiniteDimensional ℝ E]

/-- The normalized pullback of a distribution invariant under the two
root-triple fields factors through integration over the orbit box. -/
theorem exists_rankOneNullOrbitFactor
    (hD : IsInvariantUnderLinearFields ρ D)
    (hH : ∀ (z : Z) (u v y : ℝ), ρ H (A (z, ![u, v, y])) = A (0, ![2 * u, -2 * v, 0]))
    (hF : ∀ (z : Z) (u v y : ℝ), ρ F (A (z, ![u, v, y])) = A (0, ![0, 2 * y, -u]))
    {U : Opens (Z × ℝ)} {l r : ℝ} (hlr : l < r)
    (hbox : productTestDomain U (openIntervalBox 2 l r) ≤ chartSource e) :
    ∃ S : 𝓓'(U, ℂ), ∀ f,
      jacobianNormalizedOpenChartDistribution (contDiffOn_rankOneNullOrbitChart A Ω)
        ((contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn) J hbox
        (rankOneNullOrbitChart_target_subset A Ω) D f =
      S (productFiberIntegralTest volume f) := by
  let Q := openIntervalBox 2 l r
  let W := productTestDomain U Q
  let T := jacobianNormalizedOpenChartDistribution (contDiffOn_rankOneNullOrbitChart A Ω)
    ((contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn) J hbox
    (rankOneNullOrbitChart_target_subset A Ω) D
  have hpos (p : P) (hp : p ∈ W) : 0 < p.2 0 :=
    ((mem_rankOneNullOrbitChart_source A Ω p).mp (hbox hp)).1
  have hT (t : O) (f : 𝓓(W, ℝ)) : T (TestFunction.lineDerivCLM ℝ (0, t) f) = 0 := by
    let u : P → ℝ := fun p => p.2 0
    have hu : ContDiffOn ℝ ∞ u W :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp
        contDiff_snd).contDiffOn
    have hcoef : ContDiffOn ℝ ∞ (fun p : P => (t 0 / (2 * u p)) • H - (t 1 / u p) • F) W :=
      ((contDiffOn_const.div (contDiffOn_const.mul hu) (fun p hp => by
        exact mul_ne_zero (by norm_num) (hpos p hp).ne')).smul contDiffOn_const).sub
      ((contDiffOn_const.div hu (fun p hp => (hpos p hp).ne')).smul contDiffOn_const)
    have hz := eval_chartDistribution_eq_zero_of_liftedLinearField
      (contDiffOn_rankOneNullOrbitChart A Ω) (contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn
      J hbox (rankOneNullOrbitChart_target_subset A Ω) hD
      (contDiffOn_const (c := ((0 : Z × ℝ), t))) hcoef
      (fun p hp => rankOneNullOrbitChart_lift hH hF (hpos p hp) t) f
    have hsign : vectorFieldDivergenceTest (Ω := W)
        (contDiffOn_const (c := ((0 : Z × ℝ), t))) f = -TestFunction.lineDerivCLM ℝ (0, t) f := by
      ext p
      rw [vectorFieldDivergenceTest_apply, neg_apply, lineDerivCLM_smoothTest_apply]
      simp [vectorFieldDivergence]
    rwa [hsign, map_neg, neg_eq_zero] at hz
  have hmid : (fun _ : Fin 2 => (l + r) / 2) ∈ Q := by
    apply mem_openIntervalBox.mpr
    intro i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hmid
  refine ⟨T.comp (productKernelTestCLM
    (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ)), ?_⟩
  exact eval_eq_of_annihilates_boxDerivatives 2 hlr T hT χ hχ

end Langlands.Archimedean
