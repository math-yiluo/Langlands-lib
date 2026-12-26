import Langlands.Endoscopy.GenericIntertwining.ProjectedLine
import Langlands.Endoscopy.GenericIntertwining.ResidualOperator

/-! # Jacquet tests of the original meromorphic entry -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G}

namespace LeviParabolic

/-- A family of linear forms analytic on every flat family at `s`. -/
def AnalyticTestAt (Q : LeviParabolic M) (K : Subgroup G) (π : ℂ → Representation ℂ M V)
    (ℓ : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))) (s : ℂ) : Prop :=
  ∀ f : ∀ z, Q.toParabolic.sections (π z), Q.Flat K π f →
    AnalyticAt ℂ (fun z => ℓ z (f z)) s

theorem MeromorphicEntry.test {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    (h : P.MeromorphicEntry Q K π J) {s : ℂ}
    {ℓ : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    (hℓ : Q.AnalyticTestAt K π ℓ s)
    {f : ∀ z, P.toParabolic.sections (π z)} (hf : P.Flat K π f) :
    MeromorphicAt (fun z => ℓ z (J z (f z))) s := by
  obtain ⟨d, hd, ⟨t, ht⟩, hj⟩ := h
  obtain ⟨n, a, g, ha, hg, he⟩ := hj f hf
  have hn : ∀ᶠ z in 𝓝[≠] s, d z ≠ 0 := by
    by_contra hh
    have hz : ∃ᶠ z in 𝓝[≠] s, d z = 0 := hh
    exact ht (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) t)
  have hm : AnalyticAt ℂ (fun z => ∑ i, a i z * ℓ z (g i z)) s :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i s trivial).mul (hℓ (g i) (hg i))
  refine (hm.meromorphicAt.fun_div (hd s trivial).meromorphicAt).congr ?_
  filter_upwards [hn] with z hz
  apply (div_eq_iff hz).mpr
  rw [mul_comm]
  simpa only [map_smul, smul_eq_mul, map_sum] using (congrArg (ℓ z) (he z hz)).symm

end LeviParabolic

variable [MeasurableSpace G] {D E : Parabolic G} {w : Lift D E}
    {π : ℂ → Representation ℂ D.M V}
    {S : Set (LeviParabolic D.M)} {L : ∀ z, SameLeviFamily D.M (π z)}
    {r : ℂ → LeviParabolic D.M → LeviParabolic D.M → ℂ}
    {R : SameLeviFamily D.M (π 0)} {κ c a : ℂ → ℂ} {s : ℂ}

namespace Lift.JacquetLine

/-- The continued target Jacquet integral tests the meromorphic same-Levi
entry after left translation by a compact representative. -/
theorem test_entry (y : w.JacquetLine K π) (hw : w.rep ∈ K)
    (hL : D.toLevi.MeromorphicEntry w.pullback K π (fun z => L z D.toLevi w.pullback))
    (f : ∀ z, D.sections (π z)) (hf : Flat D K π f) :
    MeromorphicOn (fun z => (y.Ωw z).val (w.normalizedOperator (π z) (L z) 1 (f z))) y.S := by
  intro t ht
  let T (z : ℂ) := (w.transports_pullback.conjugator.left (π z)).toIntertwiningMap.toLinearMap
  let ℓ (z : ℂ) := (y.Ωw z).val.comp (T z)
  have ha : w.pullback.AnalyticTestAt K π ℓ t := by
    intro g hg
    exact y.target.analytic (fun z => T z (g z))
      (fun z k hk => hg z 0 _ (K.mul_mem (K.inv_mem hw) hk)) t ht
  have he : (fun z => (y.Ωw z).val (w.normalizedOperator (π z) (L z) 1 (f z))) =
      fun z => ℓ z (L z D.toLevi w.pullback (f z)) := by
    funext z
    change (y.Ωw z).val ((1 : ℂ) • T z _) = _
    rw [one_smul]
    rfl
  rw [he]
  exact hL.test ha (f := f) (fun z z' k hk => (hf z k hk).trans (hf z' k hk).symm)

theorem whittaker_of_meromorphic (y : w.JacquetLine K π)
    (hw : w.rep ∈ K) (h₁ : D.toLevi ∈ S) (h₂ : w.pullback ∈ S)
    (hL : D.toLevi.MeromorphicEntry w.pullback K π (fun z => L z D.toLevi w.pullback))
    (hs : s ∈ y.S) (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z),
      c z * (y.Ωw z).val (w.normalizedOperator (π z) (L z) 1 f) = (y.Ω z).val f)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : SameLeviFamily.IsNormalizedValue K S π L r 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z D.toLevi w.pullback)⁻¹) = 1) :
    w.WhittakerEquation (π 0) (w.normalizedOperator (π 0) R (κ 0)) (y.Ω 0) (y.Ωw 0) := by
  refine y.whittaker_of_entry hw h₁ h₂ ?_ hs hc he (y.test_entry hw hL) hp hR hκ hr
  exact Eventually.of_forall fun z => (Lift.entry_iff (L z) _).mpr rfl

end Lift.JacquetLine

namespace Component.ProjectedLine

variable [BorelSpace G] {H : Subgroup G} [LocallyCompactSpace H]
    {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*} [Fintype ι]
    {ε : Conjugator D E} {u : Lift D D}
    {hN : E.N ≤ H} {hP : D.N ≤ H} {hu : (ε.residual u).rep ∈ H}
    {σ : ι → ℂ → Representation ℂ (part hN).M W}
    [MeasurableSpace (WeylQuotient D.N u.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N u.pullback.N 1)]
    [MeasurableSpace u.domain] [BorelSpace u.domain]
    [MeasurableSpace (ε.residual u).domain] [BorelSpace (ε.residual u).domain]
    [MeasurableSpace (partLift hN hP (ε.residual u) hu).domain]
    [BorelSpace (partLift hN hP (ε.residual u) hu).domain]

/-- Only the original same-Levi entry needs meromorphic continuation.
On the common convergence locus it also supplies the ambient residual integral. -/
theorem exceptional_of_integrals
    {b : (ε.residual u).JacquetLine K (fun z => ε.toLift.act (π z))}
    (Y : ProjectedLine b hN hP hu σ)
    (hε : ε.rep ∈ K) (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (hk : u.rep ∈ K) (h₁ : D.toLevi ∈ S) (h₂ : u.pullback ∈ S)
    (hL : D.toLevi.MeromorphicEntry u.pullback K π (fun z => L z D.toLevi u.pullback))
    (hs : s ∈ b.S) (hc : MeromorphicOn c b.S)
    (hd : E.toLevi.HasFlatExtensions K (fun z => ε.toLift.act (π z)))
    (he : D.toLevi.HasFlatExtensions K (fun z => (ε.residual u).act (ε.toLift.act (π z))))
    {ν : Measure (WeylQuotient D.N u.pullback.N 1)} {μ : Measure u.domain}
    {m : Measure (ε.residual u).domain}
    {n : Measure (partLift hN hP (ε.residual u) hu).domain}
    (hq : MeasurePreserving u.transports_pullback.quotient ν μ)
    (hpull : MeasurePreserving (ε.quotient u) m μ)
    (hm : MeasurePreserving (partQuotient hN hP (ε.residual u) hu) m n)
    (hM : IsClosed (E.M : Set G))
    (h : ∃ᶠ z in 𝓝[≠] s, z ∈ b.S ∧
      D.toLevi.Realizes u.pullback (π z) ν (L z D.toLevi u.pullback) ∧ Y.OnSubgroup n z (c z))
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : SameLeviFamily.IsNormalizedValue K S π L r 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z D.toLevi u.pullback)⁻¹) = 1) :
    u.ExceptionalEquation ε (π 0) (u.normalizedOperator (π 0) R (κ 0))
      (b.Ω 0) (ε.target u (π 0) (b.Ωw 0)) := by
  let T (z : ℂ) := u.normalizedOperator (π z) (L z) 1
  let J (z : ℂ) := ε.untranslate u (π z) (T z)
  have hJ : ∃ᶠ z in 𝓝[≠] s, ∀ f : E.sections (ε.toLift.act (π z)),
      c z * (b.Ωw z).val (J z f) = (b.Ω z).val f := by
    refine Y.frequent hd he hm hM (h.mono ?_)
    rintro z ⟨hz, hI, hC⟩
    exact ⟨hz, ε.realizes_untranslate u (π z) hpull
      (u.realizes_normalizedOperator_one (π z) hq (L := L z) hI), hC⟩
  refine ε.jacquetBack_equation u b hε hi _ ?_
  refine (ε.jacquetBack u b hε hi).whittaker_of_meromorphic hk h₁ h₂ hL hs hc ?_ hp hR hκ hr
  simpa only [J, Conjugator.translate_untranslate, T] using
    ε.jacquetBack_coefficient u b hε hi hJ

end Component.ProjectedLine
end Langlands.Endoscopy.GenericIntertwining
