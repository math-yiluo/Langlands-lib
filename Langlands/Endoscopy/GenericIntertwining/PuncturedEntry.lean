import Langlands.Endoscopy.GenericIntertwining.FlatEquivariance

/-! # Filling a normalized entry at the center of a line -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : ℂ → Representation ℂ M V}
    {A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}

/-- A single denominator works for all inputs at every sufficiently small
nonzero parameter, even after meromorphic scalar multiplication. -/
theorem MeromorphicEntry.punctured (h : P.MeromorphicEntry Q K π A)
    {c : ℂ → ℂ} (hc : MeromorphicAt c 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P.RegularOnFlat Q K π (fun z => (c z • A z).toLinearMap) t := by
  obtain ⟨d, hd, ⟨w, hw⟩, he⟩ := h
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0 := by
    by_contra hh
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), d z = 0 := hh
    exact hw (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) w)
  filter_upwards [hn, hc.eventually_analyticAt] with t ht hct
  intro f hf
  obtain ⟨n, a, g, ha, hg, hfg⟩ := he f hf
  refine ⟨n, fun i z => (c z * (d z)⁻¹) * a i z, g,
    fun i => (hct.mul ((hd _ trivial).inv ht)).mul (ha i _ trivial), hg, ?_⟩
  filter_upwards [(hd _ trivial).continuousAt.eventually_ne ht] with z hz
  change c z • A z (f z) = _
  have h₁ := congrArg (fun v => (c z * (d z)⁻¹) • v) (hfg z hz)
  simpa only [Finset.smul_sum, ← mul_smul, mul_assoc, inv_mul_cancel₀ hz, mul_one] using h₁

/-- Replace the value at zero, retaining the prescribed operator at every
other parameter. -/
def fill (A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (B : (P.toParabolic.ind (π 0)).IntertwiningMap (Q.toParabolic.ind (π 0)))
    (z : ℂ) : (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)) :=
  if h : z = 0 then h.symm ▸ B else A z

private theorem eval_sum {n : ℕ} {g : Fin n → ∀ z, Q.toParabolic.sections (π z)}
    (hg : ∀ i, Q.Flat K π (g i)) (a : Fin n → ℂ → ℂ) (l : Module.Dual ℂ (K → V)) (z : ℂ) :
    l (Q.toParabolic.restrictTo K (π z) (∑ i, a i z • g i z)) =
      ∑ i, a i z * l (Q.toParabolic.restrictTo K (π 0) (g i 0)) := by
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : Q.toParabolic.restrictTo K (π z) (g i z) = Q.toParabolic.restrictTo K (π 0) (g i 0) :=
    funext fun k => hg i z 0 _ k.2
  rw [map_smul, map_smul, h, smul_eq_mul]

/-- A representative given on a dense open set determines a filling regular
at each point of a neighborhood if the punctured family is regular there. -/
theorem RegularEntry.fill_near (h : P.RegularEntry Q K π 0 A)
    (hi : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)
    (hA : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P.RegularOnFlat Q K π (fun z => (A z).toLinearMap) t) :
    ∃ B, ∀ᶠ t in 𝓝 (0 : ℂ), P.RegularOnFlat Q K π (fun z => (fill A B z).toLinearMap) t := by
  obtain ⟨T, ⟨O, _, hO, ho⟩, ht⟩ := h
  refine ⟨T 0, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hA] with t h₁
  intro f hf
  by_cases h : t = 0
  · subst t
    obtain ⟨n, a, g, ha, hg, he⟩ := ht f hf
    refine ⟨n, a, g, ha, hg, ?_⟩
    have hu : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (a i) z :=
      eventually_all.mpr fun i => (ha i).eventually_analyticAt
    filter_upwards [hO, hu, he.eventually_nhds, eventually_nhdsWithin_iff.mp hA] with z hz hu' he' hv
    by_cases h₀ : z = 0
    · subst z
      simpa [fill] using he'.self_of_nhds
    change fill A (T 0) z (f z) = _
    simp only [fill, h₀, ↓reduceDIte]
    apply Q.toParabolic.restrictTo_injective K hi
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    rw [map_sub, sub_eq_zero, eval_sum hg]
    have hs : AnalyticAt ℂ (fun x => ∑ i, a i x * l (Q.toParabolic.restrictTo K (π 0) (g i 0))) z :=
      Finset.analyticAt_fun_sum _ fun i _ => (hu' i).mul analyticAt_const
    apply tendsto_nhds_unique_of_frequently_eq ((hv h₀).test hf l).continuousAt hs.continuousAt
    refine ((mem_closure_iff_frequently.mp hz).and_eventually he').mono ?_
    rintro u ⟨hu₀, he₀⟩
    change l (Q.toParabolic.restrictTo K (π u) (A u (f u))) = _
    rw [← ho hu₀, he₀, eval_sum hg]
  obtain ⟨n, a, g, ha, hg, he⟩ := h₁ h f hf
  refine ⟨n, a, g, ha, hg, ?_⟩
  filter_upwards [he, eventually_ne_nhds h] with z hz hz'
  simpa only [fill, hz', ↓reduceDIte] using hz

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
