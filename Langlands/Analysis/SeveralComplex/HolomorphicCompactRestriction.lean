import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Compact restriction for holomorphic functions -/

open Filter Metric Set Topology

noncomputable section

namespace Langlands.Analysis.SeveralComplex

local notation "Coords(" d ")" => (Fin d → ℂ)

variable {d : ℕ} {U V K : Set (Coords(d))}

/-- In a uniform limit on a larger ball, the complex derivatives converge uniformly on
a smaller ball. Consequently the limit is complex differentiable at the center. -/
private theorem differentiableAt_of_tendstoUniformlyOn_closedBall
    {f : ℕ → Coords(d) → ℂ} {g : Coords(d) → ℂ} {x : Coords(d)} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x (2 * r) ⊆ U) (hU : IsOpen U)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hg : TendstoUniformlyOn f g atTop (closedBall x (2 * r))) :
    DifferentiableAt ℂ g x := by
  classical
  have hsub {y : Coords(d)} (hy : y ∈ ball x r) :
      closedBall y r ⊆ closedBall x (2 * r) := by
    apply closedBall_subset_closedBall'
    rw [mem_ball] at hy
    linarith
  have hd : UniformCauchySeqOn (fun n => fderiv ℂ (f n)) atTop (ball x r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn (ε * r / 2) (by positivity)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    have hder := norm_fderiv_le hU ((hf m).sub (hf n)) hr ((hsub hy).trans hball)
      fun z hz => (by
        simpa [dist_eq_norm] using (hN m hm n hn z (hsub hy hz)).le :
        ‖(f m - f n) z‖ ≤ ε * r / 2)
    have hyU : y ∈ U := hball (hsub hy (mem_closedBall_self hr.le))
    rw [fderiv_sub ((hf m).differentiableAt (hU.mem_nhds hyU))
      ((hf n).differentiableAt (hU.mem_nhds hyU))] at hder
    rw [dist_eq_norm]
    exact hder.trans_lt ((div_lt_iff₀ hr).mpr (by nlinarith))
  have hlim (y : Coords(d)) (hy : y ∈ ball x r) :
      ∃ L, Tendsto (fun n => fderiv ℂ (f n) y) atTop (𝓝 L) :=
    cauchySeq_tendsto_of_complete (hd.cauchySeq hy)
  let L : Coords(d) → Coords(d) →L[ℂ] ℂ :=
    fun y => if hy : y ∈ ball x r then (hlim y hy).choose else 0
  have hL : TendstoUniformlyOn (fun n => fderiv ℂ (f n)) L atTop (ball x r) :=
    hd.tendstoUniformlyOn_of_tendsto fun y hy => by
      simpa only [L, dite_eq_left hy] using (hlim y hy).choose_spec
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hL
    (fun n y hy => ((hf n).differentiableAt
      (hU.mem_nhds (hball (hsub hy (mem_closedBall_self hr.le))))).hasFDerivAt)
    (fun y hy => hg.tendsto_at (hsub hy (mem_closedBall_self hr.le)))
    (mem_ball_self hr)).differentiableAt

/-- Extend a continuous function on a subset by zero for use with `DifferentiableOn`. -/
def extendZero (f : C(U, ℂ)) (x : Coords(d)) : ℂ := by
  classical
  exact if hx : x ∈ U then f ⟨x, hx⟩ else 0

@[simp] theorem extendZero_of_mem (f : C(U, ℂ)) {x : Coords(d)} (hx : x ∈ U) :
    extendZero f x = f ⟨x, hx⟩ := by
  simp [extendZero, hx]

/-- Holomorphic functions with the topology induced by the compact-open topology of
continuous functions. On an open set the zero extension is differentiable at every
point of the set precisely when the original function is holomorphic. -/
def holomorphicFunctions (U : Set (Coords(d))) : Submodule ℂ C(U, ℂ) where
  carrier := {f | DifferentiableOn ℂ (extendZero f) U}
  zero_mem' := by
    apply (differentiableOn_const (c := (0 : ℂ))).congr
    intro x hx
    simp [extendZero, hx]
  add_mem' {f g} hf hg := by
    apply (DifferentiableOn.add hf hg).congr
    intro x hx
    simp [extendZero, hx]
  smul_mem' a f hf := by
    apply (DifferentiableOn.const_smul hf a).congr
    intro x hx
    simp [extendZero, hx]

/-- On an open set, complex differentiability is equivalent to admitting an
analytic extension as a germ at each point. -/
theorem mem_holomorphicFunctions_iff (hU : IsOpen U) {f : C(U, ℂ)} :
    f ∈ holomorphicFunctions U ↔
      ∀ x : U, ∃ g : Coords(d) → ℂ, AnalyticAt ℂ g x.1 ∧
        ∀ᶠ z in 𝓝 x.1, ∀ hz : z ∈ U, f ⟨z, hz⟩ = g z := by
  change DifferentiableOn ℂ (extendZero f) U ↔ _
  constructor
  · intro hf x
    exact ⟨extendZero f, analyticOnNhd_of_differentiableOn hU hf x.1 x.2,
      Eventually.of_forall fun _ hz => (extendZero_of_mem f hz).symm⟩
  · intro hf x hx
    obtain ⟨g, hg, he⟩ := hf ⟨x, hx⟩
    apply (hg.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hx, he] with z hz h
    exact (extendZero_of_mem f hz).trans (h hz)

theorem isClosed_holomorphicFunctions [FirstCountableTopology C(U, ℂ)] (hU : IsOpen U) :
    IsClosed (holomorphicFunctions U : Set C(U, ℂ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hball : closedBall x (2 * r) ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRU
  let coeToU : closedBall x (2 * r) → U := Set.inclusion hball
  have hK : IsCompact (range coeToU) := by
    let : CompactSpace (closedBall x (2 * r)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_range (continuous_inclusion hball)
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hg _ hK
  have hlimit : TendstoUniformlyOn (fun n => extendZero (f n)) (extendZero g)
      atTop (closedBall x (2 * r)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn y hy
    simpa only [extendZero_of_mem, hball hy] using
      hn (coeToU ⟨y, hy⟩) (mem_range_self (f := coeToU) ⟨y, hy⟩)
  exact (differentiableAt_of_tendstoUniformlyOn_closedBall hr hball hU hf hlimit).differentiableWithinAt

private theorem equicontinuous_restrict_of_bound {ι : Type*} (f : ι → Coords(d) → ℂ)
    (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    {r M : ℝ} (hr : 0 < r) (hKU : cthickening (2 * r) K ⊆ U)
    (hM : 0 ≤ M) (hbound : ∀ i x, x ∈ cthickening (2 * r) K → ‖f i x‖ ≤ M) :
    Equicontinuous (fun (i : ι) (x : K) => f i x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (M / r + 1)), lt_min hr (by positivity), ?_⟩
  intro y hy i
  have hyx : dist (y : Coords(d)) x < r := hy.trans_le (min_le_left _ _)
  have hzK {z : Coords(d)} (hz : z ∈ closedBall (x : Coords(d)) r) :
      closedBall z r ⊆ cthickening (2 * r) K :=
    (closedBall_subset_closedBall' (by rw [mem_closedBall] at hz; linarith)).trans
      (closedBall_subset_cthickening x.2 _)
  have hdiff : ∀ z ∈ closedBall (x : Coords(d)) r, DifferentiableAt ℂ (f i) z :=
    fun z hz => (hf i).differentiableAt (hU.mem_nhds (hKU (hzK hz (mem_closedBall_self hr.le))))
  have hder : ∀ z ∈ closedBall (x : Coords(d)) r, ‖fderiv ℂ (f i) z‖ ≤ M / r :=
    fun z hz => norm_fderiv_le hU (hf i) hr ((hzK hz).trans hKU) fun w hw => hbound i w (hzK hz hw)
  have hdist : dist (f i x) (f i y) ≤ M / r * dist (y : Coords(d)) x := by
    rw [dist_comm (f i x), dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hder (convex_closedBall _ _)
      (mem_closedBall_self hr.le) hyx.le
  have hsmall : dist (y : Coords(d)) x < ε / (M / r + 1) := hy.trans_le (min_le_right _ _)
  refine hdist.trans_lt ?_
  calc
    M / r * dist (y : Coords(d)) x ≤ (M / r + 1) * dist (y : Coords(d)) x := by gcongr; linarith
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp hsmall

/-- Restriction of continuous functions along inclusion of subsets. -/
def continuousMapRestriction {X : Type*} [TopologicalSpace X] {S T : Set X}
    (h : T ⊆ S) : C(S, ℂ) →L[ℂ] C(T, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨Set.inclusion h, continuous_inclusion h⟩

/-- Evaluation of the iterated complex derivative at a point is continuous in the
compact-open topology on holomorphic functions. -/
theorem continuous_holomorphicIteratedFDeriv (hU : IsOpen U) (x : U) (k : ℕ) :
    Continuous fun f : holomorphicFunctions U => iteratedFDeriv ℂ k (extendZero f.1) x.1 := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hdiff (f : holomorphicFunctions U) :
      ContDiffAt ℂ k (extendZero f.1) x.1 :=
    (analyticAt_of_differentiableOn hU f.2 x.2).contDiffAt
  let D : holomorphicFunctions U →ₗ[ℂ] (Coords(d) [×k]→L[ℂ] ℂ) :=
    { toFun := fun f => iteratedFDeriv ℂ k (extendZero f.1) x.1
      map_add' := fun f g => by
        have he : extendZero (f + g).1 = extendZero f.1 + extendZero g.1 := by
          funext z
          by_cases hz : z ∈ U <;> simp [extendZero, hz]
        rw [he, iteratedFDeriv_add_apply (hdiff f) (hdiff g)]
      map_smul' := fun c f => by
        have he : extendZero (c • f).1 = c • extendZero f.1 := by
          funext z
          by_cases hz : z ∈ U <;> simp [extendZero, hz]
        rw [he, iteratedFDeriv_const_smul_apply (hdiff f)]
        rfl }
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU x.1 x.2
  let r := s / 2
  have hr : 0 < r := by positivity
  have hball : closedBall x.1 r ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsU
  let : CompactSpace (closedBall x.1 r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a := (continuousMapRestriction hball).domRestrict (holomorphicFunctions U)
  have hnorm (f : holomorphicFunctions U) : ‖D f‖ ≤ ‖a f‖ * ((k : ℝ) / r) ^ k := by
    apply norm_iteratedFDeriv_le hU f.2 k hr hball
    intro z hz
    rw [extendZero_of_mem _ (hball hz)]
    exact ContinuousMap.norm_coe_le_norm (f := a f) ⟨z, hz⟩
  have hc : Continuous fun f : holomorphicFunctions U => ‖a f‖ * ((k : ℝ) / r) ^ k :=
    a.continuous.norm.mul continuous_const
  have hD : Tendsto D (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm hnorm (by
      simpa only [map_zero, norm_zero, zero_mul] using (hc.continuousAt (x := 0)).tendsto)
  change Continuous D
  refine continuous_iff_continuousAt.mpr fun f => ?_
  have hsub : Tendsto (fun g => g - f) (𝓝 f) (𝓝 0) := by
    have h : Continuous fun g : holomorphicFunctions U => g - f := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      exact continuous_subtype_val.sub continuous_const
    have ht := (h.continuousAt (x := f)).tendsto
    change Tendsto (fun g => g - f) (𝓝 f) (𝓝 (f - f)) at ht
    have hzero : f - f = (0 : holomorphicFunctions U) :=
      Subtype.ext (sub_self (f : C(U, ℂ)))
    simpa only [hzero] using ht
  have hDf : Tendsto (fun g => D (g - f) + D f) (𝓝 f) (𝓝 (D f)) := by
    simpa only [Function.comp_apply, zero_add] using
      (hD.comp hsub).add (tendsto_const_nhds (x := D f))
  change Tendsto D (𝓝 f) (𝓝 (D f))
  convert hDf using 1
  funext g
  rw [D.map_sub g f, sub_add_cancel]

private theorem restrict_mem_holomorphicFunctions (h : V ⊆ U)
    (f : holomorphicFunctions U) :
    continuousMapRestriction h f.1 ∈ holomorphicFunctions V := by
  have hf : DifferentiableOn ℂ (extendZero f.1) U := f.2
  apply (hf.mono h).congr
  intro x hx
  rw [extendZero_of_mem _ hx, extendZero_of_mem _ (h hx)]
  rfl

/-- Restriction of holomorphic functions, continuous in their compact-open topologies. -/
def holomorphicRestriction (h : V ⊆ U) :
    holomorphicFunctions U →L[ℂ] holomorphicFunctions V :=
  ((continuousMapRestriction h).domRestrict _).codRestrict _ (restrict_mem_holomorphicFunctions h)

/-- From holomorphic functions on an open set to continuous functions on a compact subset,
restriction is compact in the compact-open topologies. -/
theorem isCompactOperator_continuousMapRestriction (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    IsCompactOperator ((continuousMapRestriction hKU).domRestrict (holomorphicFunctions U)) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let R := cthickening δ K
  let : CompactSpace R := isCompact_iff_compactSpace.mp hK.cthickening
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let a := (continuousMapRestriction hδU).domRestrict (holomorphicFunctions U)
  let B := a ⁻¹' ball 0 1
  have hB : B ∈ 𝓝 (0 : holomorphicFunctions U) :=
    a.continuous.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : C(R, ℂ)) zero_lt_one)
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℂ
  let G : B → BoundedContinuousFunction K ℂ := fun i => e (continuousMapRestriction hKU i.1.1)
  have hbound (i : B) (x : Coords(d)) (hx : x ∈ R) : ‖extendZero i.1.1 x‖ ≤ 1 := by
    rw [extendZero_of_mem _ (hδU hx)]
    have hi : a i.1 ∈ ball 0 1 := i.2
    rw [mem_ball, dist_zero_right] at hi
    exact (ContinuousMap.norm_coe_le_norm (f := a i.1) ⟨x, hx⟩).trans hi.le
  have hG (i : B) (x : K) : G i x = extendZero i.1.1 x := by
    rw [extendZero_of_mem _ (hKU x.2)]
    rfl
  have hEq : Equicontinuous (fun (i : B) (x : K) => G i x) := by
    simp only [hG]
    have htwo : 2 * (δ / 2) = δ := by ring
    apply equicontinuous_restrict_of_bound _ hU (fun i => i.1.2) (M := 1) (r := δ / 2)
      (by positivity) (by rwa [htwo]) zero_le_one
    simpa only [htwo] using hbound
  have hcompact : IsCompact (closure (range G)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    · rintro _ x ⟨i, rfl⟩
      rw [mem_closedBall, dist_zero_right, hG]
      exact hbound i x (self_subset_cthickening K x.2)
    · let j : range G → B := fun i => i.2.choose
      have hj (i : range G) : G (j i) = i.1 := i.2.choose_spec
      simpa only [Function.comp_def, hj] using hEq.comp j
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨B, hB, e.symm '' closure (range G), hcompact.image e.symm.continuous, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨G ⟨f, hf⟩, subset_closure (mem_range_self (f := G) ⟨f, hf⟩), e.symm_apply_apply _⟩

/-- Montel compactness of the restriction to an open set whose compact closure is
contained in the source open set. -/
theorem isCompactOperator_holomorphicRestriction (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsCompact (closure V)) (hKU : closure V ⊆ U) :
    IsCompactOperator (holomorphicRestriction (subset_closure.trans hKU)) := by
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  have hR : IsCompactOperator ((continuousMapRestriction (subset_closure.trans hKU)).domRestrict
      (holomorphicFunctions U)) :=
    (isCompactOperator_continuousMapRestriction hU hK hKU).continuous_comp
      (continuousMapRestriction (T := V) subset_closure).continuous
  exact hR.codRestrict _ (isClosed_holomorphicFunctions hV)

end Langlands.Analysis.SeveralComplex
