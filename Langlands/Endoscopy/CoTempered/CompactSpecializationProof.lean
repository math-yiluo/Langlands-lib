import Langlands.Endoscopy.CoTempered.CompactSpecialization
import Langlands.Endoscopy.CoTempered.CompactCoefficientsProof
import Langlands.Endoscopy.CoTempered.NormalizerComparisonProof
import Langlands.Endoscopy.UnitaryGermProof
import Langlands.LocalFactor.Analytic.ReciprocalEntire

/-! # Specialization on the spaces of induced sections -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MaximalReflection Filter _root_.Topology Langlands.LocalFactor
universe g r

namespace CompactSpecialization

private theorem off_zero {d : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : ∃ z, d z ≠ 0) (x : ℂ) : ∀ᶠ s in 𝓝[≠] x, d s ≠ 0 :=
  ReciprocalEntire.denominator_eventually_ne_zero
    ⟨d, fun s => (hd s trivial).differentiableAt, hn⟩ x

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A B : Series.{g,r,0} ℂ K)
  (R : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act)

set_option maxHeartbeats 1100000 in
private theorem compare (hR : A.ClearedValues B R)
    (N : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) (U : Set ℂ)
    (hN : A.ClearedValues B N) (hu : IsOpen U) (hn : U.Nonempty)
    (he : ∀ s ∈ U, R s = N s) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), R s = N s := by
  obtain ⟨d, hd, hd', hr⟩ := hR
  obtain ⟨e, he₁, he₂, hn'⟩ := hN
  obtain ⟨z,hz⟩ := hn
  filter_upwards [off_zero hd hd' 0, off_zero he₁ he₂ 0] with s hs ht
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  obtain ⟨v,rfl⟩ := (A.chart 0 s).surjective f
  apply B.restrict_injective s
  funext k
  apply NormalizerComparison.eq_of_dual
  intro l
  obtain ⟨p,hp,hp'⟩ := hr v k l
  obtain ⟨q,hq,hq'⟩ := hn' v k l
  have h : AnalyticOnNhd ℂ (e * p - d * q) Set.univ :=
    (he₁.mul hp).sub (hd.mul hq)
  have heq : ∀ᶠ t in 𝓝[≠] z, (e * p - d * q) t = 0 := by
    filter_upwards [off_zero hd hd' z, off_zero he₁ he₂ z,
      mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz)] with t hd₀ he₀ ht₀
    simp only [Pi.sub_apply, Pi.mul_apply, ← hp' t hd₀, ← hq' t he₀, he t ht₀]
    rw [mul_left_comm, sub_self]
  have hh := h.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ z) heq.frequently (Set.mem_univ s)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, ← hp' s hs, ← hq' s ht] at hh
  rw [sub_eq_zero, mul_left_comm] at hh
  exact mul_left_cancel₀ ht (mul_left_cancel₀ hs hh)

set_option maxHeartbeats 1000000 in
private theorem meromorphic (hR : A.ClearedValues B R) (hb : IsAdmissible (B.induced 0).act) :
    UnitaryGerm.MeromorphicFamily (A.inChart B R) := by
  intro f
  constructor
  · have ha : IsSmooth (A.induced 0).act := Induction.smoothInduced_smooth _ _
    obtain ⟨J,hJ⟩ := ha f
    refine ⟨fixedVectors (B.induced 0).act (K ⊓ J).toSubgroup, hb.2 (K ⊓ J), ?_⟩
    filter_upwards with s k
    let g : K := ⟨k.val,k.property.1⟩
    have hf : (A.induced 0).act g.val f = f := hJ ⟨k.val,k.property.2⟩
    let y := R s (A.chart 0 s f)
    change (B.induced 0).act g.val (B.chart s 0 y) = B.chart s 0 y
    dsimp only [y]
    rw [← B.chart_act s 0 g, ← (R s).isIntertwining, ← A.chart_act 0 s g, hf]
  · intro l
    obtain ⟨d,hd,hn,h⟩ := hR
    obtain ⟨n,k,hk⟩ := (compactCoefficients.{g,r,0} (G := G) (K := K)).1 A B 0 f
    obtain ⟨ω, hω⟩ := hk l
    choose a ha he using fun i => h f (k i) (ω i)
    have hh := Finset.analyticOnNhd_sum Finset.univ (fun i _ => ha i)
    refine ((hh 0 trivial).meromorphicAt.div (hd 0 trivial).meromorphicAt).congr ?_
    filter_upwards [off_zero hd hn 0] with s hs
    change (∑ i, a i) s / d s = l (B.chart s 0 (R s (A.chart 0 s f)))
    rw [div_eq_iff hs, mul_comm, hω s (R s), Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (he i s hs).symm

private def action (x : G) (s : ℂ) : Module.End ℂ (A.induced 0).Sec :=
  (A.chart s 0).toLinearMap.comp (((A.induced s).act x).comp (A.chart 0 s).toLinearMap)

set_option maxHeartbeats 800000 in
private theorem action_finite (ha : IsAdmissible (A.induced 0).act) (x : G)
    (f : (A.induced 0).Sec) :
    ∃ U : Submodule ℂ (A.induced 0).Sec, FiniteDimensional ℂ U ∧ ∀ s, action A x s f ∈ U := by
  obtain ⟨J,hJ⟩ := ha.1 f
  have hc : Continuous (MulAut.conj x⁻¹).toMonoidHom := by
    change Continuous fun k : G => x⁻¹ * k * (x⁻¹)⁻¹
    fun_prop
  let H := K ⊓ (K ⊓ J).comap (MulAut.conj x⁻¹).toMonoidHom hc
  refine ⟨fixedVectors (A.induced 0).act H.toSubgroup, ha.2 H, fun s k => ?_⟩
  let u : K := ⟨k.val,k.property.1⟩
  have hv : x⁻¹ * u.val * x ∈ K ⊓ J := by
    have h : x⁻¹ * u.val * (x⁻¹)⁻¹ ∈ K ⊓ J := k.property.2
    rwa [inv_inv] at h
  let v : K := ⟨_,hv.1⟩
  have he : u.val * x = x * v.val := by
    change u.val * x = x * (x⁻¹ * u.val * x)
    group
  have hf : (A.induced 0).act v.val f = f := hJ ⟨_,hv.2⟩
  change (A.induced 0).act u.val (A.chart s 0 ((A.induced s).act x (A.chart 0 s f))) =
    A.chart s 0 ((A.induced s).act x (A.chart 0 s f))
  rw [← A.chart_act s 0 u, ← Module.End.mul_apply, ← map_mul, he, map_mul,
    Module.End.mul_apply, ← A.chart_act 0 s v, hf]

private theorem action_eval {a : A.D.M → ℝ} (ha : IsLine A.family a)
    (x : G) (f : (A.induced 0).Sec) (k : K) (ω : Module.Dual ℂ A.A) :
    AnalyticAt ℂ (fun s => ω ((action A x s f).1.1 k.val)) 0 := by
  obtain ⟨p,j,hp⟩ := A.iwasawa (k.val * x)
  let m := A.D.split.projection p
  let δ : ℂ := A.D.half.toMonoidHom p
  have he (s : ℂ) : ω ((action A x s f).1.1 k.val) =
      Complex.exp (s * a m) * ω (δ • A.family 0 m (f.1.1 j.val)) := by
    change ω ((A.chart s 0 ((A.induced s).act x (A.chart 0 s f))).1.1 k.val) = _
    rw [A.chart_eval]
    change ω ((A.chart 0 s f).1.1 (k.val * x)) = _
    rw [hp]
    refine (congrArg ω ((A.chart 0 s f).1.2 p j.val)).trans ?_
    change ω (δ • A.family s m ((A.chart 0 s f).1.1 j.val)) = _
    rw [A.chart_eval]
    erw [ha s m, LinearMap.smul_apply, smul_comm, map_smul, smul_eq_mul]
  simp_rw [he]
  exact (analyticAt_id.mul analyticAt_const).cexp.mul analyticAt_const

private theorem dual_top {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (M : Submodule ℂ (Module.Dual ℂ U)) (hco : M.dualCoannihilator = ⊥) : M = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M), hco,
    Submodule.dualAnnihilator_bot]

set_option maxHeartbeats 1300000 in
private theorem action_regular {a : A.D.M → ℝ} (ha : IsLine A.family a)
    (had : IsAdmissible (A.induced 0).act) (x : G) :
    UnitaryGerm.MeromorphicFamily (action A x) ∧
      UnitaryGerm.Value (action A x) ((A.induced 0).act x) := by
  have h : UnitaryGerm.Regular (action A x) := by
    intro f l
    obtain ⟨U,hU,hf⟩ := action_finite A had x f
    let g : ℂ → U := fun s => ⟨_,hf s⟩
    let M : Submodule ℂ (Module.Dual ℂ U) :=
      { carrier := {φ | AnalyticAt ℂ (fun s => φ (g s)) 0}
        add_mem' := fun {φ ψ} hφ hψ => by
          show AnalyticAt ℂ (fun s => φ (g s) + ψ (g s)) 0
          exact hφ.add hψ
        zero_mem' := by
          show AnalyticAt ℂ (fun _ => (0 : ℂ)) 0
          exact analyticAt_const
        smul_mem' := fun c φ hφ => by
          show AnalyticAt ℂ (fun s => c * φ (g s)) 0
          exact analyticAt_const.mul hφ }
    have hco : M.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply A.restrict_injective 0
      funext k
      apply NormalizerComparison.eq_of_dual
      intro ω
      let φ := ω.comp ((LinearMap.proj k).comp ((A.restrict 0).comp U.subtype))
      have hφ : φ ∈ M := action_eval A ha x f k ω
      rw [Submodule.coe_zero, map_zero, Pi.zero_apply, map_zero]
      exact (Submodule.mem_dualCoannihilator u).mp hu φ hφ
    have htop := dual_top M hco
    exact show l.comp U.subtype ∈ M from htop ▸ Submodule.mem_top
  constructor
  · intro f
    obtain ⟨U,hU,hf⟩ := action_finite A had x f
    exact ⟨⟨U,hU,.of_forall hf⟩, fun l => (h f l).meromorphicAt⟩
  · intro f l
    refine ⟨_, h f l, ?_, .rfl⟩
    change l (A.chart 0 0 ((A.induced 0).act x (A.chart 0 0 f))) = _
    rw [A.chart_self, A.chart_self]

private theorem chart_cancel (s : ℂ) (f : (A.induced s).Sec) :
    A.chart 0 s (A.chart s 0 f) = f :=
  (A.chart 0 s).apply_symm_apply f

set_option maxHeartbeats 1000000 in
private theorem intertwines {a : A.D.M → ℝ} {b : B.D.M → ℝ}
    (ha : IsLine A.family a) (hb : IsLine B.family b)
    (had : IsAdmissible (A.induced 0).act) (hbd : IsAdmissible (B.induced 0).act)
    (hm : UnitaryGerm.MeromorphicFamily (A.inChart B R))
    (r : (A.induced 0).Sec →ₗ[ℂ] (B.induced 0).Sec)
    (hr : UnitaryGerm.Value (A.inChart B R) r) :
    ∃ j : (A.induced 0).act.IntertwiningMap (B.induced 0).act, j.toLinearMap = r := by
  refine ⟨⟨r, ?_⟩, rfl⟩
  intro x
  obtain ⟨hmA,hA⟩ := action_regular A ha had x
  have hB := (action_regular B hb hbd x).2
  apply LinearMap.ext
  intro f
  apply NormalizerComparison.eq_of_dual
  intro l
  refine tendsto_nhds_unique_of_eventuallyEq (hr.limit_comp hA hmA f l)
    (hB.limit_comp hr hm f l) ?_
  filter_upwards with s
  simp only [Series.inChart, action, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Representation.IntertwiningMap.coe_toLinearMap, chart_cancel, (R s).isIntertwining]

private theorem clear_update (hR : A.ClearedValues B R)
    (T : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act)
    (hT : ∀ s, s ≠ 0 → T s = R s) : A.ClearedValues B T := by
  obtain ⟨d,hd,hn,h⟩ := hR
  refine ⟨fun s => s * d s, fun z hz => analyticAt_id.mul (hd z hz), ?_, ?_⟩
  · obtain ⟨s,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and (off_zero hd hn 0)).exists
    exact ⟨s,mul_ne_zero h₁ h₂⟩
  · intro f k ω
    obtain ⟨p,hp,he⟩ := h f k ω
    refine ⟨fun s => s * p s, fun z hz => analyticAt_id.mul (hp z hz), fun s hs => ?_⟩
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hs
    rw [hT s h₁, mul_assoc, he s h₂]

private theorem compact_of_holomorphic
    (h : Charts.Holomorphic A.induced B.induced (A.chart 0) (B.chart 0) R) :
    A.CompactValue B R := by
  intro f k ω c g hg
  have ht : AnalyticAt ℂ g 0 :=
    (A.holomorphic_iff B R).mp h _ (A.flat_chart 0 f) (ω.comp (LinearMap.proj k))
  exact tendsto_nhds_unique ht.continuousAt.continuousWithinAt hg

end CompactSpecialization

open CompactSpecialization

set_option maxHeartbeats 1200000 in
/-- Extend the family in the compact charts and specialize its intertwining law. -/
theorem compactSpecialization : CompactSpecializationStatement.{g,r} := by
  intro G _ _ _ _ K A B R hR
  refine ⟨CompactSpecialization.compare A B R hR, ?_⟩
  intro a b P Q ha hb had hbd hfreq
  have hm := meromorphic A B R hR hbd
  obtain ⟨r,hr⟩ := UnitaryGerm.exists_value P Q hm hfreq
  obtain ⟨j,rfl⟩ := intertwines A B R ha hb had hbd hm r hr
  let T := Function.update R 0 j
  have hT : ∀ s, s ≠ 0 → T s = R s := fun s hs => Function.update_of_ne hs _ _
  have ht : Charts.Holomorphic A.induced B.induced (A.chart 0) (B.chart 0) T := by
    intro f l
    obtain ⟨p,hp,h₀,he⟩ := hr f l
    apply hp.congr
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [he, self_mem_nhdsWithin] with s hs hs'
      change p s = l (B.chart s 0 (T s (A.chart 0 s f)))
      rw [hT s hs']
      exact hs.symm
    · change p 0 = l (B.chart 0 0 (T 0 (A.chart 0 0 f)))
      rw [B.chart_self, A.chart_self, show T 0 = j from Function.update_self ..]
      exact h₀
  exact ⟨T,hT,clear_update A B R hR T hT,compact_of_holomorphic A B T ht,ht⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
