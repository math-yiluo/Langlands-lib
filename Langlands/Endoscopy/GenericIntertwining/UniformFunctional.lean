import Langlands.Endoscopy.GenericIntertwining.GalleryContinuation
import Langlands.Endoscopy.GenericIntertwining.TestedEntry

/-! # Continuing a functional identity uniformly in the section -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open CompactTesting
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}

namespace LeviParabolic

variable {A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {c : ℂ → ℂ}

/-- The denominator excludes a set independent of both the section and the test. -/
theorem MeromorphicEntry.regularTests (h : P.MeromorphicEntry Q K π A) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, ∀ v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z)),
      Q.AnalyticTestAt K π v t →
      P.AnalyticTestAt K π (fun z => (v z).comp (A z).toLinearMap) t := by
  obtain ⟨d, hd, ⟨w, hw⟩, he⟩ := h
  have hn : ∀ᶠ z in 𝓝[≠] s, d z ≠ 0 := by
    by_contra h₀
    have hf : ∃ᶠ z in 𝓝[≠] s, d z = 0 := h₀
    exact hw (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) w)
  filter_upwards [hn] with t ht
  intro v hv f hf
  obtain ⟨n, a, g, ha, hg, hfg⟩ := he f hf
  have hm : AnalyticAt ℂ (fun z => ∑ i, a i z * v z (g i z)) t :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i t trivial).mul (hv _ (hg i))
  apply (hm.div (hd t trivial) ht).congr
  filter_upwards [(hd t trivial).continuousAt.eventually_ne ht] with z hz
  apply (div_eq_iff hz).mpr
  rw [mul_comm]
  simpa only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    map_smul, smul_eq_mul, map_sum] using (congrArg (v z) (hfg z hz)).symm

/-- A coefficient equation on a connected continuation domain. Each flat input
can have its own accumulation point. -/
structure CoefficientRelation (P Q : LeviParabolic M) (K : Subgroup G)
    (π : ℂ → Representation ℂ M V)
    (A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z)))
    (v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))) (c : ℂ → ℂ) (S : Set ℂ) : Prop where
  connected : IsPreconnected S
  source : ∀ t ∈ S, P.AnalyticTestAt K π u t
  target : ∀ t ∈ S, Q.AnalyticTestAt K π v t
  scalar : MeromorphicOn c S
  test : ∀ f : ∀ z, P.toParabolic.sections (π z), P.Flat K π f →
    ∃ s ∈ S, ∃ᶠ z in 𝓝[≠] s, c z * v z (A z (f z)) = u z (f z)

theorem CoefficientRelation.uniform {S : Set ℂ}
    (h : P.CoefficientRelation Q K π A u v c S)
    (hA : P.MeromorphicEntry Q K π A) (hx : P.HasFlatExtensions K π) {t : ℂ} (ht : S ∈ 𝓝 t) :
    ∀ᶠ z in 𝓝[≠] t, ∀ f, c z * v z (A z f) = u z f := by
  filter_upwards [hA.regularTests t, (h.scalar t (mem_of_mem_nhds ht)).eventually_continuousAt,
    mem_nhdsWithin_of_mem_nhds ht] with z hz hc hs
  intro x
  obtain ⟨f, hf, rfl⟩ := hx z x
  have hh : MeromorphicOn (fun z => c z * v z (A z (f z))) S :=
    fun w hw => (h.scalar w hw).mul (hA.test (h.target w hw) hf)
  have hu : AnalyticOnNhd ℂ (fun z => u z (f z)) S := fun w hw => h.source w hw f hf
  obtain ⟨s, hs', he⟩ := h.test f hf
  exact eq_at_of_meromorphicOn_of_eventuallyEq hh hu.meromorphicOn h.connected hs' hs
    (((hh s hs').frequently_eq_iff_eventuallyEq (hu.meromorphicOn s hs')).mp he)
    (hc.mul (hz v (h.target z hs) f hf).continuousAt) (hu z hs).continuousAt

/-- Compose two local coefficient relations near a common interior point.
The input to the reverse comparison varies with the parameter. -/
theorem CoefficientRelation.opposite
    {B : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (P.toParabolic.ind (π z))}
    {S T : Set ℂ} {a b : ℂ → ℂ} {t : ℂ}
    (h₁ : P.CoefficientRelation Q K π A u v a S)
    (h₂ : Q.CoefficientRelation P K π B v u b T)
    (hA : P.MeromorphicEntry Q K π A) (hB : Q.MeromorphicEntry P K π B)
    (hx : P.HasFlatExtensions K π) (hy : Q.HasFlatExtensions K π)
    (hs : S ∈ 𝓝 t) (ht : T ∈ 𝓝 t) (hc : MeromorphicAt c t)
    (h : ∃ᶠ z in 𝓝[≠] t, a z * b z * c z = 1) :
    ∀ᶠ z in 𝓝[≠] t, ∀ f, u z (B z (A z f)) = c z * u z f := by
  have hm : MeromorphicAt (fun z => a z * b z * c z) t :=
    ((h₁.scalar t (mem_of_mem_nhds hs)).mul (h₂.scalar t (mem_of_mem_nhds ht))).mul hc
  have he : ∀ᶠ z in 𝓝[≠] t, a z * b z * c z = 1 :=
    (hm.frequently_eq_iff_eventuallyEq (g := fun _ => 1) analyticAt_const.meromorphicAt).mp h
  filter_upwards [he, h₁.uniform hA hx hs, h₂.uniform hB hy ht] with z hz h₃ h₄
  intro f
  rw [← h₃ f, ← h₄ (A z f), ← mul_assoc (a z), ← mul_assoc, mul_comm (c z), hz, one_mul]

/-- An accumulating operator equality to a meromorphic scalar extends on
one dense open set for the entire induced representation. -/
theorem MeromorphicEntry.scalar_onDense
    {B : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (P.toParabolic.ind (π z))}
    (hB : P.MeromorphicEntry P K π B) (X : P.FlatPicture K π) (hc : MeromorphicOn c Set.univ)
    {s : ℂ} (h : ∃ᶠ z in 𝓝[≠] s, ∀ f, B z f = c z • f) :
    OnDense (fun z => ∀ f, B z f = c z • f) := by
  apply OnDense.of_punctured
  intro t
  filter_upwards [hB.regularTests t, (hc t trivial).eventually_continuousAt] with z hz hr
  intro x
  obtain ⟨f, hf, rfl⟩ := X.extensions z x
  apply (X.fiber z).symm.injective
  apply eq_of_forall_dual_eq
  intro l
  let u (z : ℂ) := l.comp (X.fiber z).symm.toLinearMap
  have hu (w : ℂ) : P.AnalyticTestAt K π u w := by
    intro g hg
    have he : (fun z => u z (g z)) = fun _ : ℂ => l (g 0) :=
      funext fun z => congrArg l (X.symm_apply hg z)
    rw [he]
    exact analyticAt_const
  have ha : MeromorphicOn (fun z => u z (B z (f z))) Set.univ := fun w _ => hB.test (hu w) hf
  have hb : MeromorphicOn (fun z => c z * u z (f z)) Set.univ :=
    fun w hw => (hc w hw).mul (hu w _ hf).meromorphicAt
  have he : ∃ᶠ w in 𝓝[≠] s, u w (B w (f w)) = c w * u w (f w) :=
    h.mono fun w hw => by rw [hw, map_smul, smul_eq_mul]
  change u z (B z (f z)) = u z (c z • f z)
  rw [map_smul, smul_eq_mul]
  exact eq_at_of_meromorphicOn_of_eventuallyEq ha hb isPreconnected_univ (Set.mem_univ s)
    (Set.mem_univ z) (((ha s trivial).frequently_eq_iff_eventuallyEq (hb s trivial)).mp he)
    (hz u (hu z) f hf).continuousAt (hr.mul (hu z _ hf).continuousAt)

end LeviParabolic
end Langlands.Endoscopy.GenericIntertwining
