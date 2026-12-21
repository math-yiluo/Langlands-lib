import Langlands.Endoscopy.CoTempered.MaximalValues

/-! # Reduction of the reflected coefficients to the compact subgroup -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MaximalReflection MeasureTheory Filter _root_.Topology

universe g r

private theorem clearing_ne {d : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : ∃ s, d s ≠ 0) (t : ℂ) : ∀ᶠ s in 𝓝[≠] t, d s ≠ 0 := by
  obtain ⟨x, hx⟩ := hn
  by_contra h'
  have hz : ∃ᶠ s in 𝓝[≠] t, d s = 0 := h'
  exact hx (hd.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ t) hz (Set.mem_univ x))

private theorem regular_cleared {d h c : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : ∃ s, d s ≠ 0) (hh : AnalyticOnNhd ℂ h Set.univ)
    (he : ∀ s, d s ≠ 0 → d s * c s = h s) (t : ℂ) :
    MeromorphicAt c t ∧ (d t ≠ 0 → AnalyticAt ℂ c t) := by
  have eq (s) (hs : d s ≠ 0) : (h / d) s = c s := by
    rw [Pi.div_apply, ← he s hs, mul_div_cancel_left₀ _ hs]
  exact ⟨((hh t trivial).meromorphicAt.div (hd t trivial).meromorphicAt).congr
    ((clearing_ne hd hn t).mono eq), fun ht =>
      ((hh t trivial).div (hd t trivial) ht).congr
        (((hd t trivial).continuousAt.eventually_ne ht).mono eq)⟩

private theorem factor_value {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 = 1)
    (hv : ∀ c, Tendsto v (𝓝[≠] 0) (𝓝 c) → v 0 = c) (c : ℂ)
    (hc : Tendsto (u * v) (𝓝[≠] 0) (𝓝 c)) : (u * v) 0 = c := by
  have ht : Tendsto u (𝓝[≠] 0) (𝓝 1) := hu₀ ▸ hu.continuousAt.continuousWithinAt
  have h := hc.div ht one_ne_zero
  rw [div_one] at h
  rw [Pi.mul_apply, hu₀, one_mul]
  apply hv c
  apply h.congr'
  filter_upwards [ht.eventually_ne one_ne_zero] with s hs
  exact mul_div_cancel_left₀ _ hs

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)
  (w : Lift A.D A.D) (a : A.D.M → ℝ)
  (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate w).induced s).act)

set_option maxHeartbeats 1500000 in
private theorem reduce_coeff (ha : IsLine A.family a) (f : ∀ s, (A.induced s).Sec)
    (hf : Flat A.D K.toSubgroup A.family f) (x : G) (ω : Module.Dual ℂ A.A) :
    ∃ (u : ℂ → ℂ) (k : K) (l : Module.Dual ℂ (A.translate w).A),
      (∀ t, AnalyticAt ℂ u t) ∧ u 0 = 1 ∧
      coeff R f x ω = u * fun s => l ((R s (A.chart 0 s (f 0))).1.1 k.val) := by
  obtain ⟨p, k, rfl⟩ := A.iwasawa x
  let m := w.levi.symm (A.D.split.projection p)
  let δ : ℂ := A.D.half.toMonoidHom p
  let l : Module.Dual ℂ A.A := ω.comp (δ • A.family 0 m)
  refine ⟨fun s => Complex.exp (s * a m), k, l, fun t => ?_, by simp, ?_⟩
  · exact (analyticAt_id.mul analyticAt_const).cexp
  funext s
  unfold coeff
  rw [A.eq_chart f hf 0 s]
  let y := R s (A.chart 0 s (f 0))
  change ω (y.1.1 (p.val * k.val)) = Complex.exp (s * a m) * l (y.1.1 k.val)
  refine (congrArg ω (y.1.2 p k.val)).trans ?_
  change ω (δ • A.family s m (y.1.1 k.val)) = Complex.exp (s * a m) * ω (δ • A.family 0 m (y.1.1 k.val))
  erw [ha s m, LinearMap.smul_apply, smul_comm, map_smul, smul_eq_mul]

set_option maxHeartbeats 1800000 in
/-- The denominator in compact coordinates also controls all flat coefficients
at arbitrary group elements, with one punctured neighborhood for all tests. -/
theorem Series.clearedCoefficients (ha : IsLine A.family a)
    (hclear : A.ClearedValues (A.translate w) R) :
    (∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω, MeromorphicOn (coeff R f x ω) Set.univ) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω,
      AnalyticAt ℂ (coeff R f x ω) t := by
  obtain ⟨d, hd, hne, h⟩ := hclear
  have both (f : ∀ s, (A.induced s).Sec) (hf : Flat A.D K.toSubgroup A.family f)
      (x : G) (ω : Module.Dual ℂ A.A) (t : ℂ) :
      MeromorphicAt (coeff R f x ω) t ∧ (d t ≠ 0 → AnalyticAt ℂ (coeff R f x ω) t) := by
    obtain ⟨u, k, l, hu, _, he⟩ := reduce_coeff A w a R ha f hf x ω
    obtain ⟨b, hb, hb'⟩ := h (f 0) k l
    have hr := regular_cleared hd hne hb hb' t
    rw [he]
    exact ⟨(hu t).meromorphicAt.mul hr.1, fun ht => (hu t).mul (hr.2 ht)⟩
  refine ⟨fun f hf x ω t _ => (both f hf x ω t).1, ?_⟩
  filter_upwards [clearing_ne hd hne 0] with t ht f hf x ω
  exact (both f hf x ω t).2 ht
end

set_option maxHeartbeats 2200000 in
theorem maximalValues : MaximalValuesStatement.{g,r} := by
  intro G _ _ _ _ K A w _ ν a mult S U R ha hclear hopen hconn hzero hsub hu hn hJ
  constructor
  · intro h f k ω c
    exact h.value _ (A.flat_chart 0 f) k.val ω c
  intro hv
  have hm := (A.clearedCoefficients w a R ha hclear).1
  refine { meromorphic := fun f hf x ω => hm f hf x ω 0 trivial
           value := ?_
           openSet := hopen
           connected := hconn
           zero := hzero
           region := hsub
           openRegion := hu
           nonempty := hn
           integral := ?_
           meromorphicOn := fun f hf x ω t _ => hm f hf x ω t trivial }
  · intro f hf x ω c hc
    obtain ⟨u, k, l, hu', h₀, he⟩ := reduce_coeff A w a R ha f hf x ω
    erw [he] at hc ⊢
    exact factor_value (hu' 0) h₀ (hv (f 0) k l) c hc
  · intro s hs
    obtain ⟨J, hreal, he⟩ := hJ s hs
    exact ⟨J, hreal, fun f => by rw [inv_inv]; exact he f⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
