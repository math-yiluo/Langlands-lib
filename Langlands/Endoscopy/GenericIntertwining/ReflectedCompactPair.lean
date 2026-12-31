import Langlands.Endoscopy.GenericIntertwining.HeightWallAdjoint
import Langlands.Endoscopy.GenericIntertwining.BlockCompactValue
import Langlands.Endoscopy.GenericIntertwining.MeasuredAdjacency
import Langlands.Endoscopy.GenericIntertwining.RegularDirections

/-! # Compact adjunction on open sets and imaginary fibres -/

noncomputable section
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    {K M : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ M V} {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

/-- The two curves may be different. In a reflected comparison they
are obtained from one another by reflecting both variables. -/
theorem IsCompactAdjoint.of_two_curves
    {π τ : ℂ → Representation ℂ M V}
    {J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {B : ∀ z, (Q.toParabolic.ind (τ z)).IntertwiningMap (P.toParabolic.ind (τ z))}
    (hk : IsCompact (K : Set G)) (b : InvariantPositiveForm ρ)
    (hp : P.HasFlatExtensions K π) (hq : Q.HasFlatExtensions K τ)
    (hj : P.MeromorphicEntry Q K π J) (hb : Q.MeromorphicEntry P K τ B)
    (aj : P.HolomorphicEntryAt Q K π J 0) (ab : Q.HolomorphicEntryAt P K τ B 0)
    {a : ℂ} (h : ∃ᶠ z in 𝓝[≠] a,
      IsCompactAdjoint K μ b P Q (π z) (τ (-conj z)) (J z) (B (-conj z))) :
    IsCompactAdjoint K μ b P Q (π 0) (τ 0) (J 0) (B 0) := by
  intro f₀ g₀
  obtain ⟨f, hf, rfl⟩ := hp 0 f₀
  obtain ⟨g, hg, rfl⟩ := hq 0 g₀
  let x (z : ℂ) := Q.compactTest μ hk b (g 0) (π z) (J z (f z))
  let y (z : ℂ) := P.compactTest μ hk b (f 0) (τ z) (B z (g z))
  have hx : ∀ z, MeromorphicAt x z := fun z =>
    hj.test (Q.compactTest_analytic (μ := μ) hk b (g 0) z) hf
  have hy : ∀ z, MeromorphicAt y z := fun z =>
    hb.test (P.compactTest_analytic (μ := μ) hk b (f 0) z) hg
  have tx : ContinuousAt x 0 :=
    (aj.analytic_test (Q.compactTest_analytic (μ := μ) hk b (g 0) 0) hf).continuousAt
  have ty : ContinuousAt y 0 :=
    (ab.analytic_test (P.compactTest_analytic (μ := μ) hk b (f 0) 0) hg).continuousAt
  have ex (z : ℂ) : conj (x z) = ∫ k in (K : Set G), b.inner
      (Q.toParabolic.eval _ (J z (f z)) k) (Q.toParabolic.eval _ (g (-conj z)) k) ∂μ := by
    change conj (∫ k in (K : Set G), b.inner (Q.toParabolic.eval _ (g 0) k)
      (Q.toParabolic.eval _ (J z (f z)) k) ∂μ) = _
    rw [← integral_conj]
    apply setIntegral_congr_fun hk.measurableSet
    intro k hmem
    dsimp only
    rw [b.conj_inner_symm, hg 0 (-conj z) k hmem]
  have he : ∀ᶠ z in 𝓝[≠] a, x z = conj (y (-conj z)) := by
    apply ((hx a).frequently_eq_iff_eventuallyEq
      (SmoothModel.Wall.meromorphic_reflect (x := a) (hy _))).mp
    refine h.mono fun z hz => ?_
    apply (starRingEnd ℂ).injective
    change conj (x z) = conj (conj (y (-conj z)))
    rw [Complex.conj_conj, ex z, hz (f z) (g (-conj z))]
    apply setIntegral_congr_fun hk.measurableSet
    intro k hmem
    exact congrArg (fun v => b.inner v _) (hf z 0 k hmem)
  have hv : x 0 = conj (y 0) := by
    simpa only [map_zero, neg_zero] using
      SmoothModel.Wall.eq_reflect_of_meromorphic hx hy he tx (by simpa using ty)
  have hx0 := ex 0
  rw [map_zero, neg_zero, hv, Complex.conj_conj] at hx0
  exact hx0.symm

namespace SameLeviFamily

variable {ι : Type*} [Fintype ι] {π : (ι → ℂ) → Representation ℂ M V}
  {J : ∀ s, SameLeviFamily M (π s)} {S : Set (LeviParabolic M)}

/-- The two entries are compact adjoints at parameters `s` and `-conj s`
throughout some nonempty open set. -/
def ReflectedCompactPair (K : Subgroup G) (μ : Measure G) (b : InvariantPositiveForm ρ)
    (π : (ι → ℂ) → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    (P Q : LeviParabolic M) : Prop :=
  ∃ U : Set (ι → ℂ), IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U,
    let u := fun i => -conj (s i)
    IsCompactAdjoint K μ b P Q (π s) (π u) (J s P Q) (J u Q P)

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] in
private theorem meromorphicAt_origin {D : (ι → ℂ) → ℂ} {σ : ℂ → ι → ℂ}
    (hD : AnalyticOnNhd ℂ D univ) (hσ : AnalyticOnNhd ℂ σ univ)
    (h : ∀ γ : ℂ → ι → ℂ, (∀ᶠ z in 𝓝[≠] (0 : ℂ), D (γ z) ≠ 0) →
      P.AlongCurve Q K π γ (fun s => J s P Q))
    (hr : ∀ s, D s ≠ 0 → P.HolomorphicEntryAt Q K π (fun u => J u P Q) s)
    (h₀ : D (σ 0) ≠ 0) (hf : P.HasFlatExtensions K π)
    (hi : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k) :
    P.MeromorphicEntry Q K (π ∘ σ) (fun z => J (σ z) P Q) ∧
    P.HolomorphicEntryAt Q K (π ∘ σ) (fun z => J (σ z) P Q) 0 := by
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) ≠ 0 :=
    ((hD.continuous.comp hσ.continuous).continuousAt.eventually_ne h₀).filter_mono
      nhdsWithin_le_nhds
  refine ⟨(h σ hn).meromorphic hσ hf ?_, (hr _ h₀).comp_parameter (hσ 0 trivial) hf hi⟩
  intro g
  obtain ⟨p, hp, k, hk, e⟩ := hi g
  exact ⟨⟨p, hp⟩, ⟨k, hk⟩, e⟩

/-- The open set of reflected adjunction need not meet any particular
line of imaginary twists. -/
theorem ReflectedCompactPair.on_imaginary {b : InvariantPositiveForm ρ}
    (h : ReflectedCompactPair K μ b π J P Q)
    (hm : SameLeviFamily.MeromorphicOn K S π J) (hp : P ∈ S) (hq : Q ∈ S)
    (hk : IsCompact (K : Set G))
    (hP : P.HasFlatExtensions K π) (hQ : Q.HasFlatExtensions K π)
    (hi : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k)
    (hi' : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) :
    ∃ D : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ D univ ∧ (∃ s, D s ≠ 0) ∧
      ∀ t, D t ≠ 0 → (∀ i, -conj (t i) = t i) →
        IsCompactAdjoint K μ b P Q (π t) (π t) (J t P Q) (J t Q P) := by
  obtain ⟨U, ho, ⟨a, ha⟩, hU⟩ := h
  obtain ⟨D, hD, hn, hc, hr⟩ := hm.entry_domain hp hq
  obtain ⟨B, hB, hb, hc', hr'⟩ := hm.entry_domain hq hp
  obtain ⟨s, hs⟩ := (isOpen_dense_ne_zero hD hn hB hb).2.nonempty
  refine ⟨_, hD.mul hB, ⟨s, mul_ne_zero hs.1 hs.2⟩, ?_⟩
  intro t ht ht'
  obtain ⟨hdt, hbt⟩ := mul_ne_zero_iff.mp ht
  let X := fun z : ℂ => t + z • (a - t)
  let Y := fun z : ℂ => t + z • (fun i => conj (a i - t i))
  have hX : AnalyticOnNhd ℂ X univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hY : AnalyticOnNhd ℂ Y univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₀ : X 0 = t := by simp [X]
  have h₀' : Y 0 = t := by simp [Y]
  have h₁ : X 1 = a := by simp [X]
  have hXY (z : ℂ) : Y (-conj z) = fun i => -conj (X z i) := by
    funext i
    simp only [Y, X, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_add,
      map_mul, map_sub, neg_add, ht', neg_mul]
  obtain ⟨hj, aj⟩ := meromorphicAt_origin hD hX hc hr (h₀.symm ▸ hdt) hP hi
  obtain ⟨hl, al⟩ := meromorphicAt_origin hB hY hc' hr' (h₀'.symm ▸ hbt) hQ hi'
  have hf : ∃ᶠ z in 𝓝[≠] (1 : ℂ), IsCompactAdjoint K μ b P Q (π (X z)) (π (Y (-conj z)))
      (J (X z) P Q) (J (Y (-conj z)) Q P) := by
    apply Eventually.frequently
    filter_upwards [((hX 1 trivial).continuousAt.eventually
      (ho.eventually_mem (show X 1 ∈ U by rwa [h₁]))).filter_mono nhdsWithin_le_nhds] with z hz
    rw [hXY]
    exact hU _ hz
  have hv := IsCompactAdjoint.of_two_curves hk b (P := P) (Q := Q)
    (π := π ∘ X) (τ := π ∘ Y) (J := fun z => J (X z) P Q) (B := fun z => J (Y z) Q P)
    (hP.pullback X) (hQ.pullback Y) hj hl aj al hf
  change IsCompactAdjoint K μ b P Q (π (X 0)) (π (Y 0)) (J (X 0) P Q) (J (Y 0) Q P) at hv
  rw [h₀, h₀'] at hv
  exact hv

variable [SecondCountableTopology G] {H : M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {A : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}

omit [T2Space G] in
/-- Paired integral formulas on an open set give the reflected compact identity
for the two unramified twists there. -/
theorem ReflectedCompactPair.of_paired [SFinite μ] [μ.IsMulLeftInvariant]
    (b : InvariantPositiveForm ρ) (hs : IsSmooth ρ)
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (h : ∃ U : Set (ι → ℂ), IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U,
      let u := fun i => -conj (s i)
      PairedIntegrals K P Q (unramifiedTwist ρ H q s) (unramifiedTwist ρ H q u)
        (A s P Q) (A u Q P)) :
    ReflectedCompactPair K μ b (unramifiedTwist ρ H q) A P Q := by
  obtain ⟨U, ho, hn, hu⟩ := h
  exact ⟨U, ho, hn, fun s hU => PairedIntegrals.compact b hs hP hQ rfl rfl (hu s hU)⟩

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem dense_real_translate_ne {D : (ι → ℂ) → ℂ}
    (hD : AnalyticOnNhd ℂ D univ) (hn : ∃ s, D s ≠ 0) (t : ι → ℂ) :
    IsOpen {a : ι → ℝ | D (t + fun i => (a i : ℂ)) ≠ 0} ∧
      Dense {a : ι → ℝ | D (t + fun i => (a i : ℂ)) ≠ 0} := by
  have hv : Continuous (fun a : ι → ℝ => fun i => (a i : ℂ)) := by fun_prop
  refine ⟨isOpen_ne_fun (hD.continuous.comp (continuous_const.add hv)) continuous_const, ?_⟩
  have hu : AnalyticOnNhd ℂ (fun s : ι → ℂ => t + s) univ :=
    fun _ _ => analyticAt_const.add analyticAt_id
  obtain ⟨s, hs⟩ := hn
  exact dense_real_ne (hD.comp hu (mapsTo_univ _ _)) ⟨s - t, by simpa using hs⟩

set_option maxHeartbeats 1200000 in
/-- One ambient Hilbert space suffices for all real directions. Only the
equality of scalar norms is required on the lines, in addition to the
multivariable hypotheses on the unnormalized operators. -/
theorem ReflectedCompactPair.dense_adjointTests
    {L : OpenSubgroup G} {hL : IsCompact (L : Set G)} {b : InvariantPositiveForm ρ}
    (h : ReflectedCompactPair L (RankinSelberg.normalizedCompactOpenHaar L hL) b
      (unramifiedTwist ρ H q) A P Q)
    (hm : SameLeviFamily.MeromorphicOn L S (unramifiedTwist ρ H q) A)
    (hp : P ∈ S) (hq : Q ∈ S) (hP : P.HeightData L H) (hQ : Q.HeightData L H)
    {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ}
    {t : ι → ℂ} (ht : ∀ i, (t i).re = 0)
    (hr : Dense {a : ι → ℝ | let σ := fun z : ℂ => t + z • fun i => (a i : ℂ)
      ∃ᶠ x : ℝ in 𝓝[≠] 0, ‖r (σ (x * Complex.I)) Q P‖ = ‖r (σ (x * Complex.I)) P Q‖}) :
    Dense {a : ι → ℝ | let σ := fun z : ℂ => t + z • fun i => (a i : ℂ)
      let π := unramifiedTwist ρ H q
      let X := hP.picture ρ q σ
      let Y := hQ.picture ρ q σ
      ∃ (i : P.toParabolic.sections (π (σ 0)) →ₗ[ℂ] CompactRestriction.Space L hL b)
        (j : Q.toParabolic.sections (π (σ 0)) →ₗ[ℂ] CompactRestriction.Space L hL b),
        Function.Injective j ∧
        CompactTesting.AdjointTests i j (X.operator Y (fun z => A (σ z) P Q))
          (Y.operator X (fun z => A (σ z) Q P)) (fun z => r (σ z) P Q)
            (fun z => r (σ z) Q P)} := by
  obtain ⟨D, hD, hn, hAdj⟩ := h.on_imaginary hm hp hq hL
    (unramifiedFlat P L ρ H q hP.isOpen hP.iwasawa hP.trivial)
    (unramifiedFlat Q L ρ H q hQ.isOpen hQ.iwasawa hQ.trivial) hP.iwasawa hQ.iwasawa
  obtain ⟨ho, hd⟩ := dense_real_translate_ne hD hn t
  apply (hd.inter_of_isOpen_left hr ho).mono
  intro a ha
  let v := fun i => (a i : ℂ)
  let σ := fun z : ℂ => t + z • v
  have hσ : AnalyticOnNhd ℂ σ univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₁ : D (σ 1) ≠ 0 := by
    simpa [σ] using (show D (t + v) ≠ 0 from ha.1)
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) ≠ 0 := by
    by_contra hf
    have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) = 0 := hf
    exact h₁ (congrFun ((hD.comp hσ (mapsTo_univ _ _)).eq_of_frequently_eq
      (g := fun _ => (0 : ℂ)) analyticOnNhd_const he) 1)
  let X := hP.picture ρ q σ
  let Y := hQ.picture ρ q σ
  obtain ⟨i, _, hi⟩ := CompactRestriction.exists_embedding L hL b P
    (unramifiedTwist ρ H q (σ 0)) X.iwasawa
  obtain ⟨j, hj, he⟩ := CompactRestriction.exists_embedding L hL b Q
    (unramifiedTwist ρ H q (σ 0)) Y.iwasawa
  refine ⟨i, j, hj, ?_⟩
  have hf := CompactTesting.imaginary_frequent (r := fun z => r (σ z) P Q)
    (t := fun z => r (σ z) Q P) ha.2
  refine (hf.and_eventually hne).mono fun z hz => ⟨hz.1.2, ?_⟩
  have ht' (k : ι) : -conj (t k) = t k := by
    apply Complex.ext <;> simp [ht]
  have him (k : ι) : -conj (σ z k) = σ z k := by
    simp only [σ, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      Complex.conj_ofReal, neg_add, ht', ← neg_mul, hz.1.1]
  intro x y
  rw [he, hi]
  refine Eq.trans ?_ ((hAdj (σ z) hz.2 him (X.fiber z x) (Y.fiber z y)).trans ?_)
  · apply setIntegral_congr_fun hL.measurableSet
    intro k hk
    exact congrArg₂ b.inner (X.eval_operator Y (fun u => A (σ u) P Q) z x hk)
      (Y.eval_fiber z y hk).symm
  · apply setIntegral_congr_fun hL.measurableSet
    intro k hk
    exact congrArg₂ b.inner (X.eval_fiber z x hk)
      (Y.eval_operator X (fun u => A (σ u) Q P) z y hk).symm

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
