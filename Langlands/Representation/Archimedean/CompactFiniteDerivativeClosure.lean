import Langlands.Representation.Archimedean.OrthogonalCompactFiniteDensity
import Langlands.Representation.Archimedean.CompactSmoothApproximation
import Langlands.Representation.CompactRepresentativeWeights
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integration of compact-finite derivative relations -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Archimedean

open Langlands.FiniteVectors Langlands.CompactRepresentativeWeights

section Averaging

variable {K B : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Finite-weight averages test membership of a continuous compact family in a closed subspace. -/
private theorem mem_of_finiteWeight_integral (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ)))
    (S : Submodule ℂ B) (hS : IsClosed (S : Set B)) (F : C(K, B))
    (hF : ∀ a ∈ finiteWeights (K := K), (∫ k, a k • F k ∂μ) ∈ S) (k : K) : F k ∈ S := by
  have hint (a : C(K, ℂ)) : Integrable (fun k => a k • F k) μ :=
    (a.continuous.smul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(K, ℂ) →ₗ[ℂ] B :=
    { toFun := fun a => ∫ k, a k • F k ∂μ
      map_add' := fun a b => by
        simp only [ContinuousMap.add_apply, add_smul, integral_add (hint a) (hint b)]
      map_smul' := fun c a => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, integral_smul, RingHom.id_apply] }
  have hL : Continuous L := (L.mkContinuous (‖F‖ * μ.real univ) (fun a => by
    change ‖∫ k, a k • F k ∂μ‖ ≤ _
    rw [mul_comm (‖F‖ * μ.real univ), ← mul_assoc]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun k => by
      rw [norm_smul]
      exact mul_le_mul (a.norm_coe_le_norm k) (F.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))).continuous
  have hall (a : C(K, ℂ)) : L a ∈ S :=
    closure_minimal hF (hS.preimage hL) (hd a)
  apply closure_minimal (subset_refl _) hS
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, haI, haN⟩ := CompactSmoothAverage.exists_normalized_weight μ k
    (F.continuous.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)))
  refine ⟨L a, hall a, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact (CompactSmoothAverage.norm_integral_average_sub_le_of_support μ a F (F k) haI haN
    (fun j hj => by simpa only [dist_eq_norm] using (Metric.mem_ball.mp (ha j hj)).le)).trans_lt (half_lt_self hε)

end Averaging

section Action

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (R : G →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)
  (K : Subgroup G) [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]

local notation "V" => (FiniteVectors.subrepresentation (normCompactRepresentation K R)).toSubmodule

omit [T2Space K] [μ.IsOpenPosMeasure] in
include hR μ in
private theorem integral_fst_mem_finite (v : E) (a : C(K, ℂ)) (ha : a ∈ finiteWeights (K := K)) :
    (∫ k : K, a k • R (k : G) v ∂μ) ∈ V := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K =>
      fun x : K => a (k⁻¹ * x))) := by
    let L : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
    have he : (orbitSpan leftRegular a).map L =
        Submodule.span ℂ (range fun k : K => fun x : K => a (k⁻¹ * x)) := by
      rw [orbitSpan, Submodule.map_span, ← range_comp]
      rfl
    let : Module.Finite ℂ (orbitSpan leftRegular a) := ha
    rw [← he]
    infer_instance
  exact isFiniteVector_compactAverage_of_finiteWeight μ (R.comp K.subtype)
    (hR.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) a hfin v

include hR μ in
/-- Finite compact orbit vectors are norm dense when the finite-translation weights are dense. -/
theorem dense_normCompactFinite_of_dense_weights
    (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ))) : Dense (V : Set E) := by
  intro v
  let F : C(K, E) := ⟨fun k => R (k : G) v,
    hR.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have h := mem_of_finiteWeight_integral μ hd (V).topologicalClosure
    (V).isClosed_topologicalClosure F (fun a ha => (V).le_topologicalClosure
      (integral_fst_mem_finite R hR K μ v a ha)) 1
  change v ∈ (V).topologicalClosure
  simpa only [F, ContinuousMap.coe_mk, Subgroup.coe_one, map_one, one_apply_eq_self] using h

end Action

section Derivatives

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (R : G →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)
  (γ : ℝ → G) (hγ : Continuous γ) (h₀ : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)

local notation "U" => fun t : ℝ => R (γ t)

omit [CompleteSpace E] [TopologicalSpace G] in
include hadd in
private theorem hasDerivAt_oneParameter_shift {v w : E}
    (h : HasDerivAt (fun t => U t v) w 0) (s : ℝ) :
    HasDerivAt (fun t => U t v) (U s w) s := by
  have hd := ((U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hd' : HasDerivAt (fun t => U s (U t v)) (U s w) (s - s) := by
    rw [sub_self]
    exact hd
  have hs := hd'.comp_sub_const s s
  refine hs.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change U t v = U s (U (t - s) v)
  rw [← mul_apply_eq_comp, ← map_mul, ← hadd, add_sub_cancel]

/-- The subspace of a vector and its derivative at the identity of the one-parameter action. -/
private def derivativePairs : Submodule ℂ (E × E) where
  carrier := {p | HasDerivAt (fun t => U t p.1) p.2 0}
  zero_mem' := by
    change HasDerivAt (fun t => U t 0) 0 0
    simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : E))
  add_mem' {p q} hp hq := by
    change HasDerivAt (fun t => U t (p.1 + q.1)) (p.2 + q.2) 0
    rw [show (fun t => U t (p.1 + q.1)) = (fun t => U t p.1) + (fun t => U t q.1) from
      funext fun t => map_add (U t) _ _]
    exact hp.add hq
  smul_mem' c p hp := by
    change HasDerivAt (fun t => U t (c • p.1)) (c • p.2) 0
    rw [show (fun t => U t (c • p.1)) = c • (fun t => U t p.1) from
      funext fun t => map_smul (U t) _ _]
    exact hp.const_smul c

include hR hγ h₀ hadd in
private theorem isClosed_derivativePairs : IsClosed (derivativePairs R γ : Set (E × E)) := by
  have hc (w : E) : Continuous (fun t => U t w) := hR.comp (hγ.prodMk continuous_const)
  let A (t : ℝ) (w : E) := ∫ s in 0..t, U s w
  have hA (t : ℝ) : Continuous (A t) := by
    have hcont : Continuous fun p : ℝ × E => U p.1 p.2 :=
      hR.comp ((hγ.comp continuous_fst).prodMk continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w s => U s w) (hcont.comp continuous_swap) 0 t
  have he : (derivativePairs R γ : Set (E × E)) =
      ⋂ t : ℝ, {p : E × E | U t p.1 - p.1 = A t p.2} := by
    ext p
    change HasDerivAt (fun t => U t p.1) p.2 0 ↔ _
    rw [mem_iInter]
    constructor
    · intro hd t
      change U t p.1 - p.1 = A t p.2
      have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => U s p.1) (fun s _ => hasDerivAt_oneParameter_shift R γ hadd hd s)
        ((hc p.2).intervalIntegrable 0 t)).symm
      simpa only [h₀, map_one, one_apply_eq_self] using h
    · intro hp
      have hd := (intervalIntegral.integral_hasDerivAt_right ((hc p.2).intervalIntegrable 0 0)
        (hc p.2).aestronglyMeasurable.stronglyMeasurableAtFilter (hc p.2).continuousAt).add_const p.1
      refine (show HasDerivAt (fun t => A t p.2 + p.1) p.2 0 by
        simpa only [h₀, map_one, one_apply_eq_self] using hd).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      exact (sub_eq_iff_eq_add.mp (hp t))
  rw [he]
  exact isClosed_iInter fun t => isClosed_eq
    (((U t).continuous.comp continuous_fst).sub continuous_fst) ((hA t).comp continuous_snd)

variable [IsTopologicalGroup G]
  (K : Subgroup G) [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]

local notation "V" => (FiniteVectors.subrepresentation (normCompactRepresentation K R)).toSubmodule

include hR hγ h₀ hadd μ in
/-- Extend a bounded operator's derivative relation from the compact-finite vectors by
compact averaging, and integrate it along the one-parameter subgroup. The derivative of the
compact translates of a translated finite vector is supplied as a continuous family. -/
theorem commute_oneParameter_of_compactFinite
    (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ))) (B : E →L[ℂ] E)
    (hB : ∀ v ∈ V, ∀ w, HasDerivAt (fun t => U t v) w 0 →
        HasDerivAt (fun t => U t (B v)) (B w) 0)
    (hfamily : ∀ v ∈ V, ∀ s : ℝ, ∃ d : C(K, E), ∀ k : K,
        HasDerivAt (fun t => U t (R (k : G) (U s v))) (d k) 0) :
    ∀ s v, B (U s v) = U s (B v) := by
  let J := (derivativePairs R γ ⊓ (V).comap (LinearMap.fst ℂ E E)).topologicalClosure
  let T : (E × E) →L[ℂ] E × E := B.prodMap B
  have hclosed := isClosed_derivativePairs R hR γ hγ h₀ hadd
  have hJT : (J : Set (E × E)) ⊆ T ⁻¹' (derivativePairs R γ : Set (E × E)) :=
    closure_minimal (fun p hp => hB p.1 hp.2 p.2 hp.1) (hclosed.preimage T.continuous)
  have hpair (v : E) (hv : v ∈ V) (s : ℝ) :
      ∃ w, HasDerivAt (fun t => U t (U s v)) w 0 ∧
        HasDerivAt (fun t => U t (B (U s v))) (B w) 0 := by
    obtain ⟨d, h⟩ := hfamily v hv s
    let p : C(K, E × E) := ⟨fun k => (R (k : G) (U s v), d k),
      (hR.comp (continuous_subtype_val.prodMk continuous_const)).prodMk d.continuous⟩
    have hp : p 1 ∈ J := by
      apply mem_of_finiteWeight_integral μ hd J (Submodule.isClosed_topologicalClosure _) p
      intro a ha
      have hi : Integrable (fun k => a k • p k) μ :=
        (a.continuous.smul p.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      apply Submodule.le_topologicalClosure
      constructor
      · exact ((derivativePairs R γ).restrictScalars ℝ).convex.integral_mem hclosed
          (Eventually.of_forall fun k => (derivativePairs R γ).smul_mem (a k) (h k)) hi
      · change (ContinuousLinearMap.fst ℂ E E) (∫ k : K, a k • p k ∂μ) ∈ V
        rw [← (ContinuousLinearMap.fst ℂ E E).integral_comp_comm hi]
        exact integral_fst_mem_finite R hR K μ (U s v) a ha
    have h1 := h (1 : K)
    have h2 := hJT hp
    change HasDerivAt (fun t => U t (B (R ((1 : K) : G) (U s v)))) (B (d 1)) 0 at h2
    exact ⟨d 1, by simpa only [Subgroup.coe_one, map_one, one_apply_eq_self] using h1,
      by simpa only [Subgroup.coe_one, map_one, one_apply_eq_self] using h2⟩
  intro s x
  refine closure_minimal (s := (V : Set E))
    (t := {v | B (U s v) = U s (B v)}) ?_
    (isClosed_eq (B.continuous.comp (U s).continuous) ((U s).continuous.comp B.continuous))
    (dense_normCompactFinite_of_dense_weights R hR K μ hd x)
  intro v hv
  let f (s : ℝ) := U (-s) (B (U s v))
  have he (r t : ℝ) (x : E) : U (r + t) x = U r (U t x) := by
    change R (γ (r + t)) x = R (γ r) (R (γ t) x)
    rw [hadd, map_mul, mul_apply_eq_comp]
  have hon (x : E) : U 0 x = x := by
    change R (γ 0) x = x
    rw [h₀, map_one, one_apply_eq_self]
  have hdiff (r : ℝ) : HasDerivAt f 0 r := by
    obtain ⟨w, hw, hBw⟩ := hpair v hv r
    have hA := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hw
    change HasDerivAt (fun t => B (U t (U r v))) (B w) 0 at hA
    have hD := hA.sub hBw
    rw [sub_self] at hD
    change HasDerivAt (fun t => B (U t (U r v)) - U t (B (U r v))) 0 0 at hD
    have hlim := hD.tendsto_slope_zero
    simp only [zero_add, hon, sub_self, sub_zero] at hlim
    have ht : Tendsto (fun t : ℝ => γ (-(r + t))) (𝓝[≠] (0 : ℝ)) (𝓝 (γ (-r))) := by
      have hc : Continuous (fun t : ℝ => γ (-(r + t))) :=
        hγ.comp ((continuous_const (y := r)).add continuous_id).neg
      simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim' := (hR.tendsto (γ (-r), (0 : E))).comp (ht.prodMk_nhds hlim)
    rw [map_zero] at hlim'
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    refine hlim'.congr (fun t => ?_)
    change U (-(r + t)) (t⁻¹ • (B (U t (U r v)) - U t (B (U r v)))) =
      t⁻¹ • (f (r + t) - f r)
    have hm : -(r + t) + t = -r := by ring
    have hr : ∀ a (y : E), U a (t⁻¹ • y) = t⁻¹ • U a y :=
      fun a y => ((U a).restrictScalars ℝ).map_smul _ _
    simp only [hr, map_sub, ← he, hm, add_comm t r, f]
  have hconst := is_const_of_deriv_eq_zero (fun r => (hdiff r).differentiableAt)
    (fun r => (hdiff r).deriv) s 0
  simp only [f, neg_zero, hon] at hconst
  have h := congrArg (U s) hconst
  change B (U s v) = U s (B v)
  simpa only [← he, add_neg_cancel, hon] using h

end Derivatives

end Langlands.Archimedean
