import Langlands.Representation.Archimedean.CoverSchwartzSeries
import Langlands.Representation.RealReductive.ProductChartInverse
import Mathlib.Analysis.Calculus.MeanValue

/-! # Basis expansions of mixed orbit derivatives -/

set_option autoImplicit false

noncomputable section

open Function Filter Set
open scoped Asymptotics Topology

namespace Langlands.Archimedean

private theorem hasDerivAt_rightIncrement {H V : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : Multiplicative ℝ →* H) (hγ : Continuous γ) {u d : H → V} (hdc : Continuous d)
    (hd : ∀ x r, HasDerivAt (fun s : ℝ => u (x * γ (Multiplicative.ofAdd s)))
      (d (x * γ (Multiplicative.ofAdd r))) r)
    {q : ℝ → H} {z : H} (hq : Tendsto q (𝓝 0) (𝓝 z))
    {s : ℝ → ℝ} {a : ℝ} (hs₀ : s 0 = 0) (hs : HasDerivAt s a 0) :
    HasDerivAt (fun t => u (q t * γ (Multiplicative.ofAdd (s t))) - u (q t)) (a • d z) 0 := by
  have hγ₀ : γ (Multiplicative.ofAdd (0 : ℝ)) = 1 := γ.map_one
  let e (t : ℝ) := u (q t * γ (Multiplicative.ofAdd (s t))) - u (q t) - s t • d z
  have he : e =o[𝓝 0] s := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hc : Continuous (fun x : H × ℝ => d (x.1 * γ (Multiplicative.ofAdd x.2)) - d z) :=
      (hdc.comp (continuous_fst.mul (hγ.comp (continuous_ofAdd.comp continuous_snd)))).sub
        continuous_const
    have hnear : ∀ᶠ x in 𝓝 (z, (0 : ℝ)), ‖d (x.1 * γ (Multiplicative.ofAdd x.2)) - d z‖ < ε :=
      hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa only [hγ₀, mul_one, sub_self,
        norm_zero] using hε))
    rw [nhds_prod_eq] at hnear
    obtain ⟨U, hU, W, hW, hnear'⟩ := eventually_prod_iff.1 hnear
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
    have hsmall : ∀ᶠ t in 𝓝 0, s t ∈ Metric.ball 0 δ := by
      apply hs.continuousAt.eventually
      rw [hs₀]
      exact Metric.ball_mem_nhds _ hδ
    filter_upwards [hq.eventually hU, hsmall] with t ht ht'
    let F (r : ℝ) := u (q t * γ (Multiplicative.ofAdd (r * s t))) - (r * s t) • d z
    have hF (r : ℝ) : HasDerivAt F
        (s t • (d (q t * γ (Multiplicative.ofAdd (r * s t))) - d z)) r := by
      have hline : HasDerivAt (fun x : ℝ => x * s t) (s t) r := by
        simpa using (hasDerivAt_id r).mul_const (s t)
      have h := ((hd (q t) (r * s t)).scomp r hline).sub (hline.smul_const (d z))
      change HasDerivAt F
        (s t • d (q t * γ (Multiplicative.ofAdd (r * s t))) - s t • d z) r at h
      simpa only [smul_sub] using h
    have hbound (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
        ‖s t • (d (q t * γ (Multiplicative.ofAdd (r * s t))) - d z)‖ ≤ ε * ‖s t‖ := by
      have hsW : W (r * s t) := hδW (Metric.mem_ball.2 (by
        have hδt : ‖s t‖ < δ := by simpa [Real.dist_eq] using ht'
        rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt hδt))
      rw [norm_smul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hnear' ht hsW).le (norm_nonneg _)
    have hM := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun r _ => (hF r).hasDerivWithinAt) hbound
    simpa only [F, e, one_mul, zero_mul, zero_smul, sub_zero, hγ₀, mul_one,
      sub_right_comm] using hM
  have hsO : s =O[𝓝 0] fun t : ℝ => t := by simpa only [hs₀, sub_zero] using hs.isBigO_sub
  have hlin : (fun t => s t • d z - t • (a • d z)) =o[𝓝 0] fun t : ℝ => t := by
    simpa only [hs₀, zero_smul, sub_zero] using (hs.smul_const (d z)).isLittleO
  rw [hasDerivAt_iff_isLittleO]
  simp only [hs₀, hγ₀, mul_one, sub_self, sub_zero]
  exact ((he.trans_isBigO hsO).add hlin).congr_left fun t => by
    dsimp [e]
    abel

/-- Differentiate the increment along a finite ordered product of one-parameter
subgroups, with a starting point varying continuously at time zero. -/
theorem hasDerivAt_orbitProduct {H V ι : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : ι → Multiplicative ℝ →* H) (hγ : ∀ i, Continuous (γ i))
    {u : H → V} {d : ι → H → V} (hdc : ∀ i, Continuous (d i))
    (hd : ∀ i x r, HasDerivAt (fun s : ℝ => u (x * γ i (Multiplicative.ofAdd s)))
      (d i (x * γ i (Multiplicative.ofAdd r))) r)
    {c : ι → ℝ → ℝ} {a : ι → ℝ} (hc₀ : ∀ i, c i 0 = 0) (hc : ∀ i, HasDerivAt (c i) (a i) 0)
    {z : H} (l : List ι) {q : ℝ → H} (hq : Tendsto q (𝓝 0) (𝓝 z)) :
    HasDerivAt
      (fun t => u (q t * (l.map fun i => γ i (Multiplicative.ofAdd (c i t))).prod) - u (q t))
      (l.map fun i => a i • d i z).sum 0 := by
  induction l generalizing q with
  | nil => simpa only [List.map_nil, List.prod_nil, List.sum_nil, mul_one, sub_self]
      using hasDerivAt_const (0 : ℝ) (0 : V)
  | cons i l ih =>
      let g (t : ℝ) := γ i (Multiplicative.ofAdd (c i t))
      have hg : Tendsto g (𝓝 0) (𝓝 1) := by
        have hgc := ((hγ i).comp continuous_ofAdd).continuousAt.comp (hc i).continuousAt
        change Tendsto g (𝓝 0) (𝓝 (g 0)) at hgc
        have hg₀ : g 0 = 1 := by
          dsimp only [g]
          rw [hc₀ i]
          exact (γ i).map_one
        simpa only [hg₀] using hgc
      have htail := ih (q := fun t => q t * g t) (by simpa only [mul_one] using hq.mul hg)
      have hhead := hasDerivAt_rightIncrement (γ i) (hγ i) (hdc i) (hd i) hq (hc₀ i) (hc i)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine (hhead.add htail).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      dsimp [g]
      rw [mul_assoc]
      abel

open Langlands.RealReductive Langlands.LinearLieGroup MeasureTheory

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

include hp in
/-- In a neighborhood of zero a lifted one-parameter subgroup is a product of
lifted basis subgroups. The first derivatives of the time coordinates are the
basis coordinates of its Lie direction. -/
theorem exists_coverOneParameter_factorization {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.lieAlgebra) (X : R.lieAlgebra) :
    ∃ c : ℝ → Fin d → ℝ, c 0 = 0 ∧ HasDerivAt c (b.equivFun X) 0 ∧
      (fun t : ℝ => R.coverOneParameter p X (Multiplicative.ofAdd t)) =ᶠ[𝓝 0]
        fun t => (List.ofFn fun i => R.coverOneParameter p (b i) (Multiplicative.ofAdd (c t i))).prod := by
  obtain ⟨ψ, hψ, hψ₀, hψprod⟩ := R.exists_analyticAt_productChart_inverse b
  let y (t : ℝ) : Fin d → ℝ := t • b.equivFun X
  have hy₀ : y 0 = 0 := zero_smul _ _
  have hy : HasDerivAt y (b.equivFun X) 0 := by
    simpa only [y, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (b.equivFun X)
  let c (t : ℝ) := ψ (y t)
  have hc₀ : c 0 = 0 := by simp only [c, hy₀, hψ₀]
  have hc := hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hy hy₀.symm
  have hprod : ∀ᶠ t in 𝓝 (0 : ℝ), R.exp (t • X) = R.productChart b (c t) := by
    have hy' : Tendsto y (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, hy₀] using hy.continuousAt
    filter_upwards [hy'.eventually hψprod] with t ht
    have hlin : (∑ i, y t i • b i) = t • X := by
      rw [← b.equivFun_symm_apply]
      simp only [y, map_smul, LinearEquiv.symm_apply_apply]
    simpa only [hlin, c] using ht
  let P := prodExpVal (fun i => (b i : 𝔸))
  have hP : HasDerivAt (fun t : ℝ => P (c t))
      (∑ i, (fderiv ℝ ψ 0 (b.equivFun X)) i • (b i : 𝔸)) 0 := by
    have h := (hasFDerivAt_prodExpVal_zero (fun i => (b i : 𝔸))).comp_hasDerivAt_of_eq 0 hc hc₀.symm
    simpa only [P, c, comp_def, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply] using h
  have hExp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : 𝔸))) (X : 𝔸) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t • (X : 𝔸)) (X : 𝔸) 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (X : 𝔸)
    simpa only [comp_def, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
      (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).comp_hasDerivAt_of_eq 0 ht
        (zero_smul _ _).symm
  have heq : X = ∑ i, (fderiv ℝ ψ 0 (b.equivFun X)) i • b i := by
    apply Subtype.ext
    change R.lieAlgebra.incl X =
      R.lieAlgebra.incl (∑ i, (fderiv ℝ ψ 0 (b.equivFun X)) i • b i)
    rw [map_sum]
    simp only [map_smul]
    exact hExp.unique (hP.congr_of_eventuallyEq (hprod.mono fun t ht => by
      have h := congrArg (fun g : G => (R.toUnits g : 𝔸)) ht
      rw [R.coe_toUnits_productChart, R.coe_toUnits_exp] at h
      change NormedSpace.exp (t • (X : 𝔸)) = P (c t)
      exact h))
  have hcoords : fderiv ℝ ψ 0 (b.equivFun X) = b.equivFun X := by
    have h := congrArg b.equivFun heq
    rwa [← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply, eq_comm] at h
  have hcd : HasDerivAt c (b.equivFun X) 0 := hc.congr_deriv hcoords
  refine ⟨c, hc₀, hcd, ?_⟩
  let l (t : ℝ) := R.coverOneParameter p X (Multiplicative.ofAdd t)
  let r (t : ℝ) := (List.ofFn fun i => R.coverOneParameter p (b i)
    (Multiplicative.ofAdd (c t i))).prod
  have hl₀ : l 0 = 1 := map_one _
  have hr₀ : r 0 = 1 := by simp [r, hc₀, show Multiplicative.ofAdd (0 : ℝ) = 1 from rfl]
  have hline (Y : R.lieAlgebra) : Continuous (fun t : ℝ =>
      R.coverOneParameter p Y (Multiplicative.ofAdd t)) := by
    have hcont : Continuous (fun t : ℝ => R.coverExp p (t • Y)) :=
      (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
    simpa only [R.coverOneParameter_apply p hp] using hcont
  have hrc : ContinuousAt r 0 := by
    have hcont : Continuous fun s : Fin d → ℝ =>
        (List.ofFn fun i => R.coverOneParameter p (b i) (Multiplicative.ofAdd (s i))).prod := by
      simpa only [List.map_ofFn, comp_def, id_eq] using
        (continuous_list_prod (f := fun (i : Fin d) (s : Fin d → ℝ) =>
          R.coverOneParameter p (b i) (Multiplicative.ofAdd (s i)))
          (List.ofFn id) fun i _ => (hline (b i)).comp (continuous_apply i))
    exact hcont.continuousAt.comp hcd.continuousAt
  obtain ⟨U, hU, hUp⟩ := hp.isCoveringMap.isLocalHomeomorph (1 : E)
  have hlc : ContinuousAt l 0 := (hline X).continuousAt
  have hlU : ∀ᶠ t in 𝓝 (0 : ℝ), l t ∈ U.source := by
    apply hlc.eventually_mem
    rw [hl₀]
    exact U.open_source.mem_nhds hU
  have hrU : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ U.source := by
    apply hrc.eventually_mem
    rw [hr₀]
    exact U.open_source.mem_nhds hU
  filter_upwards [hprod, hlU, hrU] with t ht hlt hrt
  apply U.injOn hlt hrt
  have hlr : p (l t) = p (r t) := by
    simpa only [l, r, map_list_prod, List.map_ofFn, comp_def, R.coverOneParameter_apply p hp,
      R.project_coverExp p hp, RealReductiveGroup.productChart, RealReductiveGroup.chartFactors] using ht
  simpa only [← hUp] using hlr

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "Γ" => coverLeftRightOneParameter R p

/-- Basis directions on the same side as the given mixed Lie direction. -/
def coverOrbitBasisDirection {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieAlgebra)
    (i : Dir) (j : Fin d) : Dir :=
  i.elim (fun _ => Sum.inl (b j)) (fun _ => Sum.inr (b j))

/-- Coordinates of a mixed Lie direction in the basis on its own side. -/
def coverOrbitBasisCoefficient {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieAlgebra)
    (i : Dir) : Fin d → ℝ :=
  i.elim b.equivFun b.equivFun

include hp in
private theorem exists_coverOrbit_factorization {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.lieAlgebra) (i : Dir) :
    ∃ c : ℝ → Fin d → ℝ, c 0 = 0 ∧ HasDerivAt c (coverOrbitBasisCoefficient R b i) 0 ∧
      (fun t : ℝ => Γ i (Multiplicative.ofAdd t)) =ᶠ[𝓝 0]
        fun t => (List.ofFn fun j => Γ (coverOrbitBasisDirection R b i j)
          (Multiplicative.ofAdd (c t j))).prod := by
  have liftFactorization (X : R.lieAlgebra) (ι : E →* E × E) :
      ∃ c : ℝ → Fin d → ℝ, c 0 = 0 ∧ HasDerivAt c (b.equivFun X) 0 ∧
        (fun t : ℝ => ι (R.coverOneParameter p X (Multiplicative.ofAdd t))) =ᶠ[𝓝 0]
          fun t => (List.ofFn fun j => ι (R.coverOneParameter p (b j)
            (Multiplicative.ofAdd (c t j)))).prod := by
    obtain ⟨c, hc₀, hc, hfact⟩ := exists_coverOneParameter_factorization R p hp b X
    refine ⟨c, hc₀, hc, hfact.mono ?_⟩
    intro t ht
    change R.coverOneParameter p X (Multiplicative.ofAdd t) =
      (List.ofFn fun j => R.coverOneParameter p (b j) (Multiplicative.ofAdd (c t j))).prod at ht
    change ι (R.coverOneParameter p X (Multiplicative.ofAdd t)) = _
    rw [ht, map_list_prod, List.map_ofFn]
    rfl
  cases i with
  | inl X => exact liftFactorization X (MonoidHom.inl E E)
  | inr X => exact liftFactorization X (MonoidHom.inr E E)

variable [MeasurableSpace E] (μ : Measure E)

local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ

include hp in
/-- Prepending one Lie direction gives the coordinate-weighted sum of the words
obtained by prepending the basis directions on its side. -/
theorem coverSchwartzOrbitDerivative_cons_basis {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.lieAlgebra) (f : S) (i : Dir) (w : List Dir)
    (z : E × E) :
    O f (i :: w) z =
      ∑ j, coverOrbitBasisCoefficient R b i j •
        O f (coverOrbitBasisDirection R b i j :: w) z := by
  obtain ⟨c, hc₀, hc, hfact⟩ := exists_coverOrbit_factorization R p hp b i
  let jDir := coverOrbitBasisDirection R b i
  have hc' (j : Fin d) : HasDerivAt (fun t : ℝ => c t j)
      (coverOrbitBasisCoefficient R b i j) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hc
  obtain ⟨hcont, hderiv, _⟩ := coverSchwartzOrbitDerivative_spec R p μ f
  have h := hasDerivAt_orbitProduct (fun j => Γ (jDir j))
    (fun j => (R.continuous_coverLeftRightOneParameter p hp (jDir j)).comp continuous_toAdd)
    (u := O f w) (d := fun j => O f (jDir j :: w)) (fun j => hcont _)
    (fun j => R.hasDerivAt_coverOrbit_at p (jDir j) (hderiv (jDir j) w))
    (fun j => congrFun hc₀ j) hc' (List.ofFn id) (q := fun _ => z) tendsto_const_nhds
  simp only [List.map_ofFn, comp_def, id_eq, List.sum_ofFn] at h
  refine ((hderiv i w z).sub_const (O f w z)).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [hfact] with t ht
  change O f w (z * Γ i (Multiplicative.ofAdd t)) - O f w z =
    O f w (z * (List.ofFn fun j => Γ (jDir j) (Multiplicative.ofAdd (c t j))).prod) - O f w z
  rw [ht]

end Langlands.Archimedean
