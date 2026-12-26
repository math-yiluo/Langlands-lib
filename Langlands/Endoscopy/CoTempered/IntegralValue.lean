import Langlands.Endoscopy.CoTempered.IntegralSeries
import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation

/-! # Identifying continued standard integrals with normalized Weyl values -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Mixed Filter _root_.Topology

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}

namespace Mixed
variable {A B : Parameters b k → Inducing.{g,r} G}
  {U : Frame K A} {V : Frame K B}
  {S T : ∀ p, (A p).act.IntertwiningMap (B p).act} {d d' : Parameters b k → ℂ}

omit [LocallyCompactSpace G] in
/-- Agreement on a chamber determines both values wherever their
denominators are nonzero. The second denominator may vanish at the
chosen chamber point. -/
theorem Cleared.eq_of_chamber (hS : Cleared U V S d) (hT : Cleared U V T d')
    (hd : AnalyticOnNhd ℂ d Set.univ) (hd' : AnalyticOnNhd ℂ d' Set.univ)
    {x : Parameters b k} (he : ∀ᶠ q in 𝓝 x, d q ≠ 0 → d' q ≠ 0 → S q = T q)
    (p : Parameters b k) (hp : d p ≠ 0) (hp' : d' p ≠ 0) : S p = T p := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  obtain ⟨f, rfl⟩ := (U.chart p).surjective f
  apply (V.chart p).symm.injective
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨a, ha, ea⟩ := hS f ℓ
  obtain ⟨c, hc, ec⟩ := hT f ℓ
  have hz : d p * d' p * (d' p * a p - d p * c p) = 0 := by
    refine ((hd.mul hd').mul ((hd'.mul ha).sub (hd.mul hc))).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ x) ?_ (Set.mem_univ p)
    filter_upwards [he] with q hq
    change d q * d' q * (d' q * a q - d q * c q) = 0
    by_cases h : d q * d' q = 0
    · rw [h, zero_mul]
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    rw [← ea q h₁, ← ec q h₂, hq h₁ h₂, mul_left_comm (d' q), sub_self, mul_zero]
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hp hp'))
  rw [← ea p hp, ← ec p hp', mul_left_comm] at h
  exact mul_left_cancel₀ hp' (mul_left_cancel₀ hp h)

end Mixed

namespace Series
variable {A B : Series.{g,r,0} (Parameters b k) K}

abbrev mixedRep (A : Series.{g,r,0} (Parameters b k) K) (p : Parameters b k) :
    Representation ℂ A.D.M A.A := (A.twisted p).representation

namespace WeylChange
variable (D : A.WeylChange B)
  (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p))
  (κ : Parameters b k → ℂ)

def entry (p : Parameters b k) :
    (A.induced p).act.IntertwiningMap (D.back.induced p).act :=
  κ p • J p A.D.toLevi D.w.pullback

/-- Flat finite expansions of the same-Levi operator give an entire
denominator for the scaled entry in the mixed charts. -/
theorem cleared_entry {S : Set (LeviParabolic A.D.M)} (hs : A.D.toLevi ∈ S)
    (ht : D.w.pullback ∈ S) (hJ : SameLeviFamily.MeromorphicOn K.toSubgroup S A.mixedRep J)
    (hκ : AnalyticOnNhd ℂ κ Set.univ) :
    ∃ d, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
      Cleared A.frame D.back.frame (D.entry J κ) d := by
  obtain ⟨d, hd, hne, h⟩ := hJ A.D.toLevi hs D.w.pullback ht
  refine ⟨d, hd, hne, ?_⟩
  intro f ℓ
  have hf : A.D.toLevi.Flat K.toSubgroup A.mixedRep (fun p => A.chart 0 p f) := by
    intro p q u hu
    exact (A.chart_eval 0 p f ⟨u, hu⟩).trans (A.chart_eval 0 q f ⟨u, hu⟩).symm
  obtain ⟨n, a, v, ha, hv, he⟩ := h _ hf
  refine ⟨fun p => κ p * ∑ i, a i p * ℓ (v i 0), hκ.mul
    (Finset.analyticOnNhd_fun_sum _ fun i _ => (ha i).mul analyticOnNhd_const), ?_⟩
  intro p hp
  have flat (i : Fin n) : (D.back.frame.chart p).symm (v i p) = v i 0 := by
    apply (D.back.frame.chart p).injective
    rw [LinearEquiv.apply_symm_apply]
    apply D.back.restrict_injective p
    change D.back.restrict p (v i p) = D.back.restrict p (D.back.chart 0 p (v i 0))
    rw [D.back.restrict_chart]
    exact funext fun u => hv i p 0 u u.property
  let l : Module.Dual ℂ (D.w.pullback.toParabolic.sections (A.mixedRep p)) :=
    ℓ.comp (D.back.frame.chart p).symm.toLinearMap
  let z : A.D.toLevi.toParabolic.sections (A.mixedRep p) := A.chart 0 p f
  have hz : d p • J p A.D.toLevi D.w.pullback z = ∑ i, a i p • v i p := he p hp
  have hl (i : Fin n) : l (v i p) = ℓ (v i 0) := congrArg ℓ (flat i)
  change d p * l (κ p • J p A.D.toLevi D.w.pullback z) = _
  have hh := congrArg l hz
  simp only [map_sum, map_smul, smul_eq_mul, hl] at hh
  rw [map_smul, smul_eq_mul, mul_left_comm, hh]

/-- Levi identification on the output sections of a Weyl operator. -/
def targetEquiv (p : Parameters b k) :
    (B.D.ind (D.w.act (A.mixedRep p))).Equiv (B.induced p).act :=
  Induction.smoothInducedEquiv B.D.P
    (twistEquiv B.D.half.toMonoidHom (Representation.Equiv.mk (D.identify p).toLinearEquiv
      (fun u => (D.identify p).isIntertwining' (B.D.split.projection u))))

def value (p : Parameters b k) : WeylValue (A.induced p) (B.induced p) :=
  ⟨A.D, B.D, D.w, A.A, A.mixedRep p, J p, κ p, Representation.Equiv.refl _, D.targetEquiv p⟩

theorem value_op (p : Parameters b k) :
    (D.value J κ p).op = (D.move p).comp (D.entry J κ p) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  let L := (D.w.transports_pullback.conjugator.left (A.mixedRep p)).toIntertwiningMap
  change B.D.map (D.identify p) (κ p • L (J p A.D.toLevi D.w.pullback f)) =
    B.D.map (D.identify p) (L (κ p • J p A.D.toLevi D.w.pullback f))
  rw [map_smul L]

end WeylChange

namespace IntegralData
variable (I : A.IntegralData B)

theorem initial_integral (p : Parameters b k) (h : A.χ p ∈ I.Ω) :
    I.initial.arrow p = I.scalar ⟨_, h⟩ • (I.J ⟨_, h⟩).sameLevi := by
  refine I.initial.arrow_eq p h _ (fun f => ?_)
  exact (map_smul (I.change.back.picture p).toLinearEquiv _ _).trans
    (congrArg (fun v : I.change.back.Space => I.scalar ⟨_, h⟩ • v)
      (I.change.compact_apply I.J p h f).symm)

/-- Identify a diagram arrow with a normalized Weyl operator from its
same-Levi integral formula on one initial chamber. -/
theorem weyl_value (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p))
    (κ : Parameters b k → ℂ) {S : Set (LeviParabolic A.D.M)} (hs : A.D.toLevi ∈ S)
    (ht : I.change.w.pullback ∈ S)
    (hJ : SameLeviFamily.MeromorphicOn K.toSubgroup S A.mixedRep J)
    (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (he : ∀ᶠ p in 𝓝 I.x, ∀ h : A.χ p ∈ I.Ω,
      I.scalar ⟨_,h⟩ • (I.J ⟨_,h⟩).sameLevi = κ p • J p A.D.toLevi I.change.w.pullback) :
    ∃ d : Parameters b k → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
      ∀ p, d p ≠ 0 → I.rational.den p ≠ 0 → I.arrow p = (I.change.value J κ p).op := by
  obtain ⟨d,hd,hn,hc⟩ := I.change.cleared_entry J κ hs ht hJ hκ
  refine ⟨d,hd,hn,?_⟩
  intro p hp hq
  have h : I.initial.arrow p = I.change.entry J κ p := by
    refine I.initial.rational.cleared.eq_of_chamber hc I.initial.rational.analytic hd
      (x := I.x) ?_ p hq hp
    filter_upwards [I.chamber, he] with q hq' eq
    exact fun _ _ => (I.initial_integral q hq').trans (eq hq')
  rw [WeylChange.value_op, ← h]
  rfl

end IntegralData
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
