import Langlands.Endoscopy.GenericIntertwining.WhittakerGerm
import Langlands.Endoscopy.GenericIntertwining.UniformFunctional

/-! # Recover a meromorphic coefficient equation from one flat section -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ M V}
    {J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {c : ℂ → ℂ} {S : Set ℂ}

/-- A single scalar comparison in the convergence region. The character
identities only need to hold on a set accumulating at zero. -/
structure SingleFlatTest (P Q : LeviParabolic M) (K : Subgroup G)
    (π : ℂ → Representation ℂ M V)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z)))
    (v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))) (c : ℂ → ℂ) (S : Set ℂ) where
  zero : 0 ∈ S
  connected : IsPreconnected S
  source : ∀ t ∈ S, P.AnalyticTestAt K π u t
  target : ∀ t ∈ S, Q.AnalyticTestAt K π v t
  scalar : MeromorphicOn c S
  U : Subgroup G
  χ : U →* ℂˣ
  initial : u 0 ∈ Whittaker.functionals U χ (P.toParabolic.ind (π 0))
  dimension : Module.finrank ℂ (Whittaker.functionals U χ (P.toParabolic.ind (π 0))) = 1
  equivariant : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
    u z ∈ Whittaker.functionals U χ (P.toParabolic.ind (π z)) ∧
    v z ∈ Whittaker.functionals U χ (Q.toParabolic.ind (π z))
  sectionAt : ∀ z, P.toParabolic.sections (π z)
  flat : P.Flat K π sectionAt
  nonzero : u 0 (sectionAt 0) ≠ 0
  compare : ∃ s ∈ S, ∃ᶠ z in 𝓝[≠] s, c z * v z (J z (sectionAt z)) = u z (sectionAt z)

/-- A common multiplier regularizes the target evaluation on every flat
section, irrespective of how the given operator was defined at its poles. -/
theorem MeromorphicEntry.regularize_test (h : P.MeromorphicEntry Q K π J)
    (hv : Q.AnalyticTestAt K π v 0) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d 0 ∧ (∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0) ∧
      ∀ f, P.Flat K π f → AnalyticAt ℂ (fun z => d z * v z (J z (f z))) 0 := by
  obtain ⟨d, hd, ⟨t, ht⟩, hj⟩ := h
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0 := by
    by_contra hh
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), d z = 0 := hh
    exact ht (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) t)
  refine ⟨fun z => z * d z, analyticAt_id.mul (hd _ trivial), ?_, ?_⟩
  · filter_upwards [hn, self_mem_nhdsWithin] with z hz hz'
    exact mul_ne_zero hz' hz
  intro f hf
  obtain ⟨n, a, g, ha, hg, he⟩ := hj f hf
  have hm : AnalyticAt ℂ (fun z => ∑ i, a i z * v z (g i z)) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i _ trivial).mul (hv _ (hg i))
  apply (analyticAt_id.mul hm).congr
  filter_upwards [eventually_nhdsWithin_iff.mp hn] with z hz
  by_cases h₀ : z = 0
  · simp [h₀]
  have he' := congrArg (v z) (he z (hz h₀))
  simp only [map_smul, smul_eq_mul, map_sum] at he'
  simp only [Pi.mul_apply, id_eq, mul_assoc, he']

namespace SingleFlatTest
variable (a : P.SingleFlatTest Q K π J u v c S) (h : P.MeromorphicEntry Q K π J)
    {X : P.FlatPicture K π}

include h in
theorem near :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z * v z (J z (a.sectionAt z)) = u z (a.sectionAt z) := by
  obtain ⟨s, hs, he⟩ := a.compare
  have hu : AnalyticOnNhd ℂ (fun z => u z (a.sectionAt z)) S :=
    fun z hz => a.source z hz _ a.flat
  have hv : MeromorphicOn (fun z => v z (J z (a.sectionAt z))) S :=
    fun z hz => h.test (a.target z hz) a.flat
  have hg : LocalCoefficientGerm c (fun z => u z (a.sectionAt z))
      (fun z => v z (J z (a.sectionAt z))) s :=
    (((a.scalar.mul hv) s hs).frequently_eq_iff_eventuallyEq (hu.meromorphicOn s hs)).mp he
  exact hg.continueOn a.connected hs a.zero a.scalar hu.meromorphicOn hv

include a h in
theorem relation (hr : X.RegularAction) : P.CoefficientRelation Q K π J u v c S := by
  refine ⟨a.connected, a.source, a.target, a.scalar, ?_⟩
  obtain ⟨d, hd, hn, hv⟩ := h.regularize_test (a.target 0 a.zero)
  obtain ⟨n, hc⟩ := a.scalar 0 a.zero
  simp only [sub_zero, smul_eq_mul] at hc
  let r := fun z : ℂ => z ^ n * d z
  let L := fun z => r z • ((c z • (v z).comp (J z).toLinearMap - u z).comp (X.fiber z).toLinearMap)
  have eval (z : ℂ) (x : P.toParabolic.sections (π 0)) :
      L z x = r z * (c z * v z (J z (X.fiber z x)) - u z (X.fiber z x)) := rfl
  have ha (x : P.toParabolic.sections (π 0)) : AnalyticAt ℂ (fun z => L z x) 0 := by
    have hr' : AnalyticAt ℂ r 0 := (analyticAt_id.pow n).mul hd
    apply ((hc.mul (hv _ (X.flat x))).sub (hr'.mul (a.source 0 a.zero _ (X.flat x)))).congr
    filter_upwards with z
    simp only [Pi.sub_apply, Pi.mul_apply, eval, mul_sub, r]
    ring
  have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), L z (a.sectionAt 0) = 0 ∧ ∀ g : a.U, ∀ x,
      L z (X.action g.val z x) = (a.χ g : ℂ) * L z x := by
    refine (a.equivariant.and_eventually (a.near h)).mono ?_
    rintro z ⟨⟨hu, hv⟩, hz⟩
    constructor
    · rw [eval, X.fiber_apply a.flat, hz, sub_self, mul_zero]
    · intro g x
      have hv' : (v z).comp (J z).toLinearMap ∈
          Whittaker.functionals a.U a.χ (P.toParabolic.ind (π z)) :=
        (Whittaker.functionalsComap (J z) ⟨_, hv⟩).property
      have ht := X.pull_equivariant hv' g x
      simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at ht
      rw [eval, eval, X.pull_equivariant hu, ht]
      ring
  intro f hf
  have ht := (X.subgroup hr a.U).vanishes ⟨_, a.initial⟩ a.dimension a.nonzero ha he (f 0)
  refine ⟨0, a.zero, ?_⟩
  apply Eventually.frequently
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds, hn, self_mem_nhdsWithin] with z hz hd' hz'
  rw [eval, X.fiber_apply hf] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero n (show z ≠ 0 from hz')) hd'))

include a h in
theorem uniform (hr : X.RegularAction) {t : ℂ} (ht : S ∈ 𝓝 t) :
    ∀ᶠ z in 𝓝[≠] t, ∀ f, c z * v z (J z f) = u z f :=
  (a.relation h hr).uniform h X.extensions ht

end SingleFlatTest
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
