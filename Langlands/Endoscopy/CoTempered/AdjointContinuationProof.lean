import Langlands.Endoscopy.CoTempered.AdjointContinuation
import Langlands.Endoscopy.CoTempered.MaximalReflectionProof
import Langlands.Endoscopy.CoTempered.NormalizerComparisonProof
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Continuing the compact adjoint identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Filter _root_.Topology MeasureTheory GenericIntertwining MaximalReflection
open scoped ComplexConjugate

universe u v

private theorem analytic_conjugate {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f (conj s)) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  exact (Complex.continuous_conj.continuousAt.tendsto.eventually hf).mono fun _ h =>
    differentiableAt_conj_conj_iff.mpr h

private theorem meromorphic_reflected {f : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f (-conj s)) :
    MeromorphicAt (fun z => conj (f (-conj z))) s := by
  have h : MeromorphicAt (fun z => f (-z)) (conj s) :=
    hf.comp_analyticAt (g := fun z => -z) (analyticAt_id.neg)
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  simpa only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj] using
    analytic_conjugate hn

private theorem analytic_reflected {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f (-conj s)) :
    AnalyticAt ℂ (fun z => conj (f (-conj z))) s :=
  analytic_conjugate (f := fun z => f (-z)) (hf.comp (f := fun z => -z) analyticAt_id.neg)

section Compact
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]
  {K : Subgroup G} {σ τ : ℂ → Representation ℂ D.M V}

/-- The whole family of output functions is locally constant in the group argument. -/
private theorem output_locallyConstant (hKo : IsOpen (K : Set G))
    (hK : ∀ x : G, ∃ (p : D.P) (k : K), x = p.val * k.val)
    (R : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s)))
    {f : ∀ z, D.sections (σ z)} (hf : Flat D K σ f) :
    IsLocallyConstant (fun x z => D.eval (τ z) (R z (f z)) x) := by
  obtain ⟨H, hH⟩ := exists_open_mem_fixed (σ 0) (f 0)
  let U : OpenSubgroup G := H ⊓ { toSubgroup := K, isOpen' := hKo }
  have hUK : U.toSubgroup ≤ K := fun _ h => (OpenSubgroup.mem_inf.mp h).2
  have hUH : U.toSubgroup ≤ H.toSubgroup := fun _ h => (OpenSubgroup.mem_inf.mp h).1
  have hfix (z : ℂ) : R z (f z) ∈ fixedVectors (D.ind (τ z)) U.toSubgroup :=
    map_mem_fixed (R z) (mem_fixed_of_res hK hUK (fun k => (hf z k k.2).symm)
      (fixedVectors_anti hUH hH))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hc : Continuous fun y : G => x⁻¹ * y := continuous_const.mul continuous_id
  have hu : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ U := hc.continuousAt.preimage_mem_nhds (by
    rw [inv_mul_cancel]; exact U.isOpen.mem_nhds U.one_mem)
  filter_upwards [hu] with y hy
  funext z
  have h := (Representation.mem_invariants _ _).mp (hfix z) ⟨_, hy⟩
  have hx := congrArg (fun t => D.eval (τ z) t x) h
  change D.eval (τ z) (R z (f z)) (x * (x⁻¹ * y)) = _ at hx
  simpa only [mul_inv_cancel_left] using hx

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- Integration on a compact open set amounts to a finite sum with constant weights
when the integrand, viewed as a function of the parameter, is locally constant in `x`. -/
private theorem compact_expansion (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (F : G → ℂ → ℂ) (hF : IsLocallyConstant F) :
    ∃ (I : Finset (ℂ → ℂ)) (c : (ℂ → ℂ) → ℂ),
      (∀ p ∈ I, ∃ x, p = F x) ∧
      ∀ z, (∫ x in (K : Set G), F x z ∂ν) = ∑ p ∈ I, c p * p z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hfin := (hF.comp_continuous (continuous_subtype_val (p := fun x => x ∈ K))).range_finite
  let I := hfin.toFinset
  let B := fun p => {x | F x = p}
  let m := ν.restrict (K : Set G)
  have hmeas (p) : MeasurableSet (B p) := (hF.isOpen_fiber p).measurableSet
  have : IsFiniteMeasure m := ⟨by simpa [m] using hKc.measure_lt_top (μ := ν)⟩
  refine ⟨I, fun p => (m.real (B p) : ℂ), ?_, fun z => ?_⟩
  · intro p hp
    obtain ⟨x, rfl⟩ := hfin.mem_toFinset.mp hp
    exact ⟨x, rfl⟩
  let t := fun p => (B p).indicator (fun _ => p z)
  calc
    _ = ∫ x, ∑ p ∈ I, t p x ∂m := by
      apply setIntegral_congr_fun hKo.measurableSet
      intro x hx
      have hmem : F x ∈ I := hfin.mem_toFinset.mpr ⟨⟨x,hx⟩, rfl⟩
      change F x z = ∑ p ∈ I, t p x
      rw [Finset.sum_eq_single_of_mem (F x) hmem]
      · exact (Set.indicator_of_mem (show x ∈ B (F x) from rfl) (fun _ => F x z)).symm
      · exact fun p _ hp => Set.indicator_of_notMem (show x ∉ B p from fun h => hp (Eq.symm h)) _
    _ = ∑ p ∈ I, ∫ x, t p x ∂m := integral_finsetSum I fun p _ =>
      (integrable_const _).indicator (hmeas p)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show (∫ x, t p x ∂m) = m.real (B p) • p z from integral_indicator_const _ (hmeas p),
        Complex.real_smul]

private theorem cross_regular (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (hK : ∀ x : G, ∃ (p : D.P) (k : K), x = p.val * k.val)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (R : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s)))
    {f : ∀ z, D.sections (σ z)} (hf : Flat D K σ f) (g : D.sections (τ 0)) (s : ℂ) :
    ((∀ x ω, MeromorphicAt (coeff R f x ω) s) →
      MeromorphicAt (fun z => cross K ν b g (R z (f z))) s) ∧
    ((∀ x ω, AnalyticAt ℂ (coeff R f x ω) s) →
      AnalyticAt ℂ (fun z => cross K ν b g (R z (f z))) s) := by
  let F := fun x z => coeff R f x (b (D.eval (τ 0) g x)) z
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [eventually_eval_eq (τ 0) g x, (IsLocallyConstant.iff_eventually_eq _).mp
      (output_locallyConstant hKo hK R hf) x] with y hy he
    funext z
    unfold F coeff
    rw [hy, show D.eval (τ z) (R z (f z)) y = _ from congrFun he z]
  obtain ⟨I, c, hI, h⟩ := compact_expansion ν hKc hKo F hF
  have hsum : (fun z => cross K ν b g (R z (f z))) = fun z => ∑ p ∈ I, c p * p z := funext h
  rw [hsum]
  constructor
  · intro hm
    refine MeromorphicAt.fun_sum (G := fun p z => c p * p z) (s := I) ?_
    intro p hp
    obtain ⟨x, rfl⟩ := hI p hp
    exact (MeromorphicAt.const _ _).mul (hm x _)
  · intro ha
    refine Finset.analyticAt_fun_sum (f := fun p z => c p * p z) I ?_
    intro p hp
    obtain ⟨x, rfl⟩ := hI p hp
    exact analyticAt_const.mul (ha x _)

omit [BorelSpace G] [ν.IsHaarMeasure] in
theorem cross_conj (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInner b)
    {π ρ : Representation ℂ D.M V} (f : D.sections π) (g : D.sections ρ) :
    conj (cross K ν b f g) = cross K ν b g f := by
  unfold cross
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => hb.1 _ _)

omit [BorelSpace G] [ν.IsHaarMeasure] in
theorem cross_smul_right (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    {π ρ : Representation ℂ D.M V} (f : D.sections π) (g : D.sections ρ) (c : ℂ) :
    cross K ν b f (c • g) = c * cross K ν b f g := by
  unfold cross
  simp only [eval_smul, map_smul, smul_eq_mul, integral_const_mul]

omit [ν.IsHaarMeasure] in
private theorem cross_flat (hKo : IsOpen (K : Set G)) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    {f : ∀ z, D.sections (σ z)} (hf : Flat D K σ f) (s : ℂ)
    {ρ : Representation ℂ D.M V} (g : D.sections ρ) :
    cross K ν b (f s) g = cross K ν b (f 0) g := by
  apply setIntegral_congr_fun hKo.measurableSet
  intro k hk
  exact congrArg (fun v => b v (D.eval ρ g k)) (hf s k hk)

end Compact

/-- Conjugate the forward pairing and reflect the reverse coefficient. The resulting
meromorphic functions coincide on the open chamber and agree at each regular point. -/
theorem adjointContinuation : AdjointContinuationStatement.{u,v} := by
  intro G _ _ _ _ _ _ V _ _ D K ν _ σ τ b e S A R R' hKc hKo hK hb hσ hτ
    hSo hSc hSz hAS hAo hAn hem hea hR hR' hreg hA
  have hS : ∀ᶠ s in imaginaryAxis, s ∈ S :=
    (eventually_mem_set.mpr (hSo.mem_nhds hSz)).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ s in imaginaryAxis, AnalyticAt ℂ e s :=
    hea.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have haxis : ∀ᶠ s in imaginaryAxis, -conj s = s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hz : s.re = 0 := hs.1
    exact Complex.ext (by simp [hz]) (by simp)
  filter_upwards [hreg, hS, he, haxis] with s hs hsS hse hjs f₁ g₁
  obtain ⟨f, hf, rfl⟩ := hσ s f₁
  obtain ⟨g, hg, rfl⟩ := hτ s g₁
  let p := fun z => cross K ν b (g 0) (R z (f z))
  let q := fun z => cross K ν b (f 0) (R' z (g z))
  have hp := cross_regular ν hKc hKo hK b R hf (g 0)
  have hq := cross_regular ν hKc hKo hK b R' hg (f 0)
  let d := fun z => e z * p z - conj (q (-conj z))
  have hd : MeromorphicOn d S := by
    intro z hz
    exact ((hem z hz).mul ((hp z).1 fun x ω => hR f hf x ω z hz)).sub
      (meromorphic_reflected ((hq (-conj z)).1 fun x ω => hR' g hg x ω z hz))
  have hds : AnalyticAt ℂ d s := by
    have hqr : AnalyticAt ℂ q (-conj s) := by rw [hjs]; exact (hq s).2 (hs.2 g hg)
    exact (hse.mul ((hp s).2 (hs.1 f hf))).sub (analytic_reflected hqr)
  obtain ⟨a, ha⟩ := hAn
  have hzero : d =ᶠ[𝓝 a] 0 := by
    filter_upwards [hAo.mem_nhds ha] with z hz
    have hz' := congrArg (conj : ℂ → ℂ) (hA z hz (f z) (g (-conj z)))
    rw [cross_conj ν b hb, cross_smul_right, cross_flat ν hKo b hg, cross_flat ν hKo b hf] at hz'
    exact sub_eq_zero.mpr hz'
  have heq : e s * p s = conj (q (-conj s)) := sub_eq_zero.mp
    (NormalizerComparison.eq_zero_of_meromorphicOn hd hSc (hAS ha) hsS hzero hds)
  rw [hjs] at heq
  change cross K ν b (e s • R s (f s)) (g s) = cross K ν b (f s) (R' s (g s))
  apply (starRingEnd ℂ).injective
  rw [cross_conj ν b hb, cross_smul_right, cross_flat ν hKo b hg, cross_flat ν hKo b hf]
  exact heq

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
