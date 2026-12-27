import Langlands.Endoscopy.GenericIntertwining.FlatPicture
import Langlands.Representation.Whittaker.Algebraic

/-! # Uniqueness of a normalized analytic family from the central fiber -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.CompactTesting

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {U : Subgroup G} {χ : U →* ℂˣ} {ρ : Representation ℂ G V}

/-- Only the action of the Whittaker subgroup needs finite analytic
expansions. No topology on `V` is required. -/
structure RegularSubgroup (ρ : Representation ℂ G V) (U : Subgroup G) where
  act : U → ℂ → Module.End ℂ V
  initial : ∀ g, act g 0 = ρ g.val
  regular : ∀ g x, Regular (fun z => act g z x)

namespace RegularSubgroup

private theorem at_zero {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z) : f 0 = g 0 :=
  tendsto_nhds_unique_of_frequently_eq hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt he

private theorem divide (L : ℂ → Module.Dual ℂ V) (ha : ∀ x, AnalyticAt ℂ (fun z => L z x) 0)
    (h : L 0 = 0) :
    ∃ B : ℂ → Module.Dual ℂ V, (∀ x, AnalyticAt ℂ (fun z => B z x) 0) ∧
      ∀ z, ∀ x, z * B z x = L z x := by
  let b := fun (z : ℂ) (x : V) => dslope (fun t => L t x) 0 z
  have hb (x : V) : AnalyticAt ℂ (fun z => b z x) 0 := by
    obtain ⟨p, hp⟩ := ha x
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have he (z : ℂ) (x : V) : z * b z x = L z x := by
    simpa only [sub_zero, smul_eq_mul, h, LinearMap.zero_apply] using
      sub_smul_dslope (fun t => L t x) 0 z
  have add (x y : V) (z : ℂ) (hz : z ≠ 0) : b z (x + y) = b z x + b z y := by
    apply mul_left_cancel₀ hz
    rw [mul_add, he, he, he, map_add]
  have mul (c : ℂ) (x : V) (z : ℂ) (hz : z ≠ 0) : b z (c • x) = c * b z x := by
    apply mul_left_cancel₀ hz
    rw [mul_left_comm z c, he, he, map_smul, smul_eq_mul]
  refine ⟨fun z => { toFun := b z, map_add' := ?_, map_smul' := ?_ }, hb, he⟩
  · intro x y
    by_cases hz : z = 0
    · subst z
      apply at_zero (hb (x + y)) ((hb x).add (hb y))
      exact (eventually_mem_nhdsWithin.frequently).mono (add x y)
    exact add x y z hz
  · intro c x
    change b z (c • x) = c * b z x
    by_cases hz : z = 0
    · subst z
      apply at_zero (hb (c • x)) (analyticAt_const.mul (hb x))
      exact (eventually_mem_nhdsWithin.frequently).mono (mul c x)
    exact mul c x z hz

variable (A : RegularSubgroup ρ U) {L : ℂ → Module.Dual ℂ V}

theorem specializes (ha : ∀ x, AnalyticAt ℂ (fun z => L z x) 0)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ g x, L z (A.act g z x) = (χ g : ℂ) * L z x) :
    L 0 ∈ Whittaker.functionals U χ ρ := by
  intro g x
  obtain ⟨n, a, y, hy, ht⟩ := A.regular g x
  have hv : AnalyticAt ℂ (fun z => L z (A.act g z x)) 0 := by
    have hv' : AnalyticAt ℂ (fun z => ∑ i, a i z * L z (y i)) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ => (hy i).mul (ha (y i))
    apply hv'.congr
    filter_upwards [ht] with z hz
    simp only [hz, map_sum, map_smul, smul_eq_mul]
  rw [← A.initial g]
  exact at_zero hv (analyticAt_const.mul (ha x)) (he.mono fun z hz => hz g x)

variable {x₀ : V} (Ω : Whittaker.functionals U χ ρ)
    (hd : Module.finrank ℂ (Whittaker.functionals U χ ρ) = 1) (hn : Ω.val x₀ ≠ 0)

include hd hn in
theorem vanishes (ha : ∀ x, AnalyticAt ℂ (fun z => L z x) 0)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), L z x₀ = 0 ∧
      ∀ g x, L z (A.act g z x) = (χ g : ℂ) * L z x) (x : V) :
    ∀ᶠ z in 𝓝 (0 : ℂ), L z x = 0 := by
  by_contra h
  obtain ⟨n, f, hf, hne, hx⟩ := (ha x).exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z x = z ^ n * f z := by
    simpa only [sub_zero, smul_eq_mul] using hx.filter_mono nhdsWithin_le_nhds
  clear h hx
  induction n generalizing L
  all_goals
    have hz : L 0 = 0 := by
      have h₀ : L 0 x₀ = 0 := at_zero (ha x₀) analyticAt_const (he.mono fun _ h => h.1)
      let T : Whittaker.functionals U χ ρ := ⟨L 0, A.specializes ha (he.mono fun _ h => h.2)⟩
      have hn' : Ω ≠ 0 := fun h => hn (by rw [h]; rfl)
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' Ω hn').mp hd T
      have hr₀ : r * Ω.val x₀ = 0 := (congrArg (fun a => a.val x₀) hr).trans h₀
      have hr' := (mul_eq_zero.mp hr₀).resolve_right hn
      change T.val = 0
      rw [← hr, hr', zero_smul]
      rfl
  case zero =>
    simp only [pow_zero, one_mul] at hp
    exact hne ((at_zero (ha x) hf hp.frequently).symm.trans (by rw [hz]; rfl))
  case succ n ih =>
    obtain ⟨B, hb, hB⟩ := divide L ha hz
    apply ih hb
    · refine (he.and_eventually self_mem_nhdsWithin).mono ?_
      rintro z ⟨⟨hz₀, hz'⟩, hne'⟩
      refine ⟨mul_left_cancel₀ (show z ≠ 0 from hne') ?_, fun g y => ?_⟩
      · rw [hB, hz₀, mul_zero]
      · apply mul_left_cancel₀ (show z ≠ 0 from hne')
        rw [mul_left_comm z (χ g : ℂ), hB, hB, hz']
    · filter_upwards [hp, self_mem_nhdsWithin] with z h₁ h₂
      apply mul_left_cancel₀ (show z ≠ 0 from h₂)
      rw [hB, h₁, pow_succ', mul_assoc]

include hd hn in
/-- The minor with the chosen test vector vanishes on the whole
connected domain, even where both of its test values vanish. -/
theorem proportional {T : ℂ → Module.Dual ℂ V} {S : Set ℂ}
    (hs : IsPreconnected S) (h₀ : 0 ∈ S)
    (ha : ∀ x, AnalyticOnNhd ℂ (fun z => L z x) S)
    (hb : ∀ x, AnalyticOnNhd ℂ (fun z => T z x) S)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ g x,
      L z (A.act g z x) = (χ g : ℂ) * L z x ∧ T z (A.act g z x) = (χ g : ℂ) * T z x)
    {z : ℂ} (hz : z ∈ S) (x : V) : L z x₀ * T z x = T z x₀ * L z x := by
  let B := fun z => L z x₀ • T z - T z x₀ • L z
  have hB (y : V) : AnalyticOnNhd ℂ (fun z => B z y) S := fun t ht =>
    ((ha x₀ t ht).mul (hb y t ht)).sub ((hb x₀ t ht).mul (ha y t ht))
  have hv : ∀ᶠ z in 𝓝 (0 : ℂ), B z x = 0 := by
    refine A.vanishes Ω hd hn (fun y => hB y _ h₀) (he.mono ?_) x
    intro t ht
    constructor
    · change L t x₀ * T t x₀ - T t x₀ * L t x₀ = 0
      rw [mul_comm, sub_self]
    · intro g y
      simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, (ht g y).1,
        (ht g y).2, mul_sub, mul_left_comm (χ g : ℂ)]
  apply sub_eq_zero.mp
  exact (hB x).eqOn_zero_of_preconnected_of_frequently_eq_zero hs h₀
    (hv.filter_mono nhdsWithin_le_nhds).frequently hz

end RegularSubgroup
end Langlands.Endoscopy.GenericIntertwining.CompactTesting

namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic.FlatPicture
open CompactTesting
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ M V}
    {X : P.FlatPicture K π} {U : Subgroup G} {χ : U →* ℂˣ}

theorem fiber_at_zero (X : P.FlatPicture K π) (x : P.toParabolic.sections (π 0)) :
    X.fiber 0 x = x := by
  obtain ⟨f, hf, rfl⟩ := X.extensions 0 x
  exact X.fiber_apply hf 0

def subgroup (hr : X.RegularAction) (U : Subgroup G) :
    RegularSubgroup (P.toParabolic.ind (π 0)) U where
  act g := X.action g.val
  initial g := by
    ext x : 1
    apply (X.fiber 0).injective
    change X.fiber 0 ((X.fiber 0).symm (P.toParabolic.ind (π 0) g.val (X.fiber 0 x))) = _
    rw [LinearEquiv.apply_symm_apply, X.fiber_at_zero x, X.fiber_at_zero]
  regular g := hr g.val

theorem pull_equivariant (X : P.FlatPicture K π) {z : ℂ}
    {L : Module.Dual ℂ (P.toParabolic.sections (π z))}
    (h : L ∈ Whittaker.functionals U χ (P.toParabolic.ind (π z)))
    (g : U) (x : P.toParabolic.sections (π 0)) :
    L (X.fiber z (X.action g.val z x)) = (χ g : ℂ) * L (X.fiber z x) := by
  change L (X.fiber z ((X.fiber z).symm (P.toParabolic.ind (π z) g.val (X.fiber z x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact h g _

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic.FlatPicture
