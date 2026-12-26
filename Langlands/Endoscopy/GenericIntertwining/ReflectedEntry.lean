import Langlands.Endoscopy.GenericIntertwining.AdjointTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallAdjoint
import Langlands.Endoscopy.GenericIntertwining.TestedEntry

/-! # Reflecting the adjoint identity for meromorphic compact entries -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining

namespace CompactTesting

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- All coefficients are meromorphic on the line and continuous at the
same parameters in a punctured neighborhood of zero. -/
structure WeakContinuation (A : ℂ → U →ₗ[ℂ] V) : Prop where
  meromorphic : ∀ x (ℓ : Module.Dual ℂ V) t, MeromorphicAt (fun z => ℓ (A z x)) t
  regular : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ x (ℓ : Module.Dual ℂ V),
    ContinuousAt (fun z => ℓ (A z x)) t

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : ℂ → U →ₗ[ℂ] V} {B : ℂ → V →ₗ[ℂ] U}

/-- Adjointness at reflected parameters on an accumulating set suffices
for adjointness on the regular part of the imaginary axis near zero. -/
theorem WeakContinuation.adjoint (hA : WeakContinuation A) (hB : WeakContinuation B)
    {e : U →ₗ[ℂ] E} {f : V →ₗ[ℂ] F} {a : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] a, ∀ x y,
      ⟪f (A z x), f y⟫_ℂ = ⟪e x, e (B (-conj z) y)⟫_ℂ)
    {r t : ℂ → ℂ} (hs : ∃ᶠ z in 𝓝[≠] (0 : ℂ), -conj z = z ∧ ‖t z‖ = ‖r z‖) :
    AdjointTests e f A B r t := by
  refine (hs.and_eventually (hA.regular.and hB.regular)).mono ?_
  rintro z ⟨⟨hz, ht⟩, hf, hg⟩
  refine ⟨ht, ?_⟩
  intro x y
  let l := (innerSL ℂ (f y)).toLinearMap.comp f
  let m := (innerSL ℂ (e x)).toLinearMap.comp e
  let p (u : ℂ) := l (A u x)
  let q (u : ℂ) := m (B u y)
  have h₁ : ∀ u, MeromorphicAt p u := hA.meromorphic x l
  have h₂ : ∀ u, MeromorphicAt q u := hB.meromorphic y m
  have he : ∀ᶠ u in 𝓝[≠] a, p u = conj (q (-conj u)) := by
    apply ((h₁ a).frequently_eq_iff_eventuallyEq
      (SmoothModel.Wall.meromorphic_reflect (x := a) (h₂ _))).mp
    refine h.mono fun u hu => ?_
    change ⟪f y, f (A u x)⟫_ℂ = conj ⟪e x, e (B (-conj u) y)⟫_ℂ
    rw [← hu, inner_conj_symm]
  have hc : ContinuousAt q (-conj z) := hz.symm ▸ (show ContinuousAt q z from hg y m)
  have hv := SmoothModel.Wall.eq_reflect_of_meromorphic h₁ h₂ he (hf x l) hc
  rw [hz] at hv
  change ⟪f y, f (A z x)⟫_ℂ = conj ⟪e x, e (B z y)⟫_ℂ at hv
  simpa only [inner_conj_symm] using congrArg conj hv

theorem imaginary_frequent {r t : ℂ → ℂ}
    (h : ∃ᶠ x : ℝ in 𝓝[≠] 0, ‖t (x * Complex.I)‖ = ‖r (x * Complex.I)‖) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), -conj z = z ∧ ‖t z‖ = ‖r z‖ := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun x : ℝ => (x : ℂ) * Complex.I) := by fun_prop
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa only [Complex.ofReal_zero, zero_mul] using hcont.tendsto (0 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  refine fun hn => h ?_
  filter_upwards [ht.eventually hn] with x hx he
  exact hx ⟨by simp, he⟩

end CompactTesting

open CompactTesting
namespace LeviParabolic.FlatPicture

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {π : ℂ → Representation ℂ M V} {P Q : LeviParabolic M}

/-- The common denominator gives continuity simultaneously for all
inputs and tests, even on infinite-dimensional induced representations. -/
theorem weakContinuation (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (hJ : P.MeromorphicEntry Q K π J) : WeakContinuation (X.operator Y J) := by
  constructor
  · intro x ℓ t
    refine hJ.test (ℓ := fun z => ℓ.comp (Y.fiber z).symm.toLinearMap) ?_ (X.flat x)
    intro f hf
    have he : (fun z => ℓ.comp (Y.fiber z).symm.toLinearMap (f z)) = fun _ : ℂ => ℓ (f 0) :=
      funext fun z => congrArg ℓ (Y.symm_apply hf z)
    rw [he]
    exact analyticAt_const
  obtain ⟨d, hd, ⟨s, hs⟩, hj⟩ := hJ
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0 := by
    by_contra hh
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), d z = 0 := hh
    exact hs (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) s)
  filter_upwards [hn] with t ht
  intro x ℓ
  obtain ⟨n, a, v, ha, hv, he⟩ := hj _ (X.flat x)
  have hnum : AnalyticAt ℂ (fun z => ∑ i, a i z * ℓ (v i 0)) t :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i t trivial).mul analyticAt_const
  apply (hnum.div (hd t trivial) ht).continuousAt.congr
  filter_upwards [(hd t trivial).continuousAt.eventually_ne ht] with z hz
  apply (div_eq_iff hz).mpr
  let L := ℓ.comp (Y.fiber z).symm.toLinearMap
  have hval (i : Fin n) : L (v i z) = ℓ (v i 0) := congrArg ℓ (Y.symm_apply (hv i) z)
  rw [mul_comm]
  change _ = d z * L (J z (X.fiber z x))
  simpa only [map_smul, map_sum, smul_eq_mul, hval] using (congrArg L (he z hz)).symm

theorem adjoint_of_reflection (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : P.toParabolic.sections (π 0) →ₗ[ℂ] E) (f : Q.toParabolic.sections (π 0) →ₗ[ℂ] F)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (L : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (P.toParabolic.ind (π z)))
    (hJ : P.MeromorphicEntry Q K π J) (hL : Q.MeromorphicEntry P K π L)
    {a : ℂ} (h : ∃ᶠ z in 𝓝[≠] a, ∀ x y,
      ⟪f (X.operator Y J z x), f y⟫_ℂ = ⟪e x, e (Y.operator X L (-conj z) y)⟫_ℂ)
    {r t : ℂ → ℂ}
    (hs : ∃ᶠ x : ℝ in 𝓝[≠] 0, ‖t (x * Complex.I)‖ = ‖r (x * Complex.I)‖) :
    AdjointTests e f (X.operator Y J) (Y.operator X L) r t :=
  (X.weakContinuation Y J hJ).adjoint (Y.weakContinuation X L hL) h (imaginary_frequent hs)

end LeviParabolic.FlatPicture
end Langlands.Endoscopy.GenericIntertwining
