import Langlands.Endoscopy.CoTempered.FlagImaginary
import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueProof

/-! # Passing from same-Levi values to the quotients on the visited flags -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Filter _root_.Topology
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k

/-- Simultaneous exclusion for a finite list of tests. -/
theorem OffZeros.forall_mem {ι : Type*} {S : Set ι} (hS : S.Finite) {P : ι → Λ → Prop}
    (h : ∀ i ∈ S, OffZeros (P i)) : OffZeros (fun p => ∀ i ∈ S, P i p) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, analyticOnNhd_const, ⟨0,one_ne_zero⟩, fun _ _ _ hi => hi.elim⟩
  | @insert i S _ _ ih =>
    have ht := ih (fun j hj => h j (Set.mem_insert_of_mem _ hj))
    apply ((h i (Set.mem_insert _ _)).and ht).imp
    intro p hp j hj
    rcases Set.mem_insert_iff.mp hj with rfl | h'
    · exact hp.1
    · exact hp.2 j h'

/-- A presentation of the factor by two entire functions. Values on either
exceptional locus need not be specified by the quotient. -/
structure ScalarRatio (r : Λ → ℂ) where
  num : Λ → ℂ
  den : Λ → ℂ
  hn : AnalyticOnNhd ℂ num Set.univ
  hd : AnalyticOnNhd ℂ den Set.univ
  nz : ∃ p, num p ≠ 0
  dz : ∃ p, den p ≠ 0
  eq : ∀ p, num p ≠ 0 → den p ≠ 0 → r p = num p / den p

theorem ScalarRatio.nonzero {r : Λ → ℂ} (x : ScalarRatio r) : OffZeros (fun p => r p ≠ 0) := by
  have h : OffZeros (fun p => x.num p ≠ 0) := ⟨_,x.hn,x.nz,fun _ h => h⟩
  have g : OffZeros (fun p => x.den p ≠ 0) := ⟨_,x.hd,x.dz,fun _ h => h⟩
  exact (h.and g).imp fun p hp => (x.eq p hp.1 hp.2).trans_ne (div_ne_zero hp.1 hp.2)

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K M : Subgroup G} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {S T : Set (LeviParabolic M)} {π : Parameters b k → Representation ℂ M V}
  {I : ∀ p, SameLeviFamily M (π p)} {R : Parameters b k → LeviParabolic M → LeviParabolic M → ℂ}

/-- The continuation and factors required only on the parabolics of interest. -/
structure SourceQuotients (K : Subgroup G) (T : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V) (I : ∀ p, SameLeviFamily M (π p))
    (R : Λ → LeviParabolic M → LeviParabolic M → ℂ) where
  mer : SameLeviFamily.MeromorphicOn K T π I
  ratio : ∀ P ∈ T, ∀ Q ∈ T, ScalarRatio (fun p => R p P Q)

namespace SourceQuotients
variable (X : SourceQuotients K T π I R)

private theorem prod_ne {d e : Λ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (he : AnalyticOnNhd ℂ e Set.univ) (hn : ∃ p, d p ≠ 0) (hm : ∃ p, e p ≠ 0) :
    ∃ p, (d * e) p ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hm
  by_contra! h
  apply hy
  refine he.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) ?_ (Set.mem_univ y)
  filter_upwards [(hd x trivial).continuousAt.eventually_ne hx] with t ht
  exact (mul_eq_zero.mp (h t)).resolve_left ht

include X in
theorem normalized : SameLeviFamily.MeromorphicOn K T π (fun p => (I p).normalize (R p)) := by
  intro P hP Q hQ
  let c := X.ratio P hP Q hQ
  obtain ⟨d,hd,hne,he⟩ := X.mer P hP Q hQ
  have hn := prod_ne (hd.mul c.hn) c.hd (prod_ne hd c.hn hne c.nz) c.dz
  refine ⟨_,(hd.mul c.hn).mul c.hd,hn,?_⟩
  intro f hf
  obtain ⟨n,a,v,ha,hv,hf'⟩ := he f hf
  refine ⟨n,fun i p => (c.den p * c.den p) * a i p,v,fun i => (c.hd.mul c.hd).mul (ha i),hv,?_⟩
  intro p hp
  obtain ⟨h,hb⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨ht,ha'⟩ := mul_ne_zero_iff.mp h
  change ((d p * c.num p) * c.den p) • ((R p P Q)⁻¹ • I p P Q (f p)) = _
  have hx : (d p * c.num p * c.den p) * (R p P Q)⁻¹ = c.den p * c.den p * d p := by
    have eq : R p P Q = c.num p / c.den p := c.eq p ha' hb
    rw [eq,inv_div]
    field_simp
  rw [← mul_smul,hx,mul_smul,hf' p ht,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm

private theorem holomorphic (fin : T.Finite) (h : SameLeviFamily.MeromorphicOn K T π I) :
    OffZeros (fun p => SameLeviFamily.HolomorphicAt K T π I p) := by
  unfold SameLeviFamily.HolomorphicAt
  refine OffZeros.forall_mem fin ?_
  intro P hP
  refine OffZeros.forall_mem fin ?_
  intro Q hQ
  obtain ⟨d,hd,hne,he⟩ := h P hP Q hQ
  refine ⟨d,hd,hne,?_⟩
  intro p hp f hf
  obtain ⟨n,a,v,ha,hv,hf'⟩ := he f hf
  refine ⟨n,fun i z => (d z)⁻¹ * a i z,v,fun i => ((hd p trivial).inv hp).mul (ha i p trivial),hv,?_⟩
  filter_upwards [(hd p trivial).continuousAt.eventually_ne hp] with z hz
  calc
    _ = (d z)⁻¹ • (d z • I z P Q (f z)) := (inv_smul_smul₀ hz _).symm
    _ = _ := by
      rw [hf' z hz, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm

include X in
theorem regular (fin : T.Finite) : OffZeros (fun p =>
    SameLeviFamily.IsNormalizedValue K T π I R p ((I p).normalize (R p))) := by
  apply (holomorphic fin X.normalized).imp
  intro p hp
  exact ⟨_,hp,fun _ _ _ _ => rfl,Set.univ,univ_mem,Set.univ,isOpen_univ,Set.Subset.rfl,
    subset_closure,fun _ _ _ _ _ _ => rfl⟩

private theorem restrict_value {p : Λ} {J : SameLeviFamily M (π p)} (sub : T ⊆ S)
    (h : SameLeviFamily.IsNormalizedValue K S π I R p J) :
    SameLeviFamily.IsNormalizedValue K T π I R p J := by
  obtain ⟨B,hB,hv,U,hU,O,ho,hu,hc,he⟩ := h
  exact ⟨B,fun P a Q b => hB P (sub a) Q (sub b),fun P a Q b => hv P (sub a) Q (sub b),
    U,hU,O,ho,hu,hc,fun z hz P a Q b => he z hz P (sub a) Q (sub b)⟩

include X in
/-- Apply the same-Levi source laws on an ambient set of flags. Only the
visited subset needs a simultaneous denominator. -/
theorem products (fin : T.Finite) (sub : T ⊆ S)
    (iw : ∀ P ∈ T, ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k)
    (flat : ∀ P ∈ T, P.HasFlatExtensions K π)
    (axis : SameLeviFamily.SourceAxisLaws K S π I R) :
    OffZeros (fun p => (∀ i, (p i).re = 0) → ((I p).normalize (R p)).MultiplicativeOn T) := by
  classical
  apply (X.regular fin).imp
  intro p hp hi P hP Q hQ U hU
  obtain ⟨diag,hm⟩ := axis p hi
  have he : ∀ A ∈ T, ∀ B ∈ T, (I p).normalize (R p) A B =
      SameLeviFamily.normalizedValue K S π I R p A B := by
    intro A a B b
    by_cases h : ∃ J, SameLeviFamily.IsNormalizedValue K S π I R p J
    · rw [SameLeviFamily.normalizedValue,dite_eq_left h,SameLeviFamily.extendByZero,
        ite_eq_left ⟨sub a,sub b⟩]
      exact hp.eq_of_isNormalizedValue iw flat (restrict_value sub h.choose_spec) A a B b
    · have hzero := diag A (sub a)
      rw [SameLeviFamily.normalizedValue,dite_eq_right h] at hzero
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro f
      have hf : f = 0 := (hzero f).symm
      change (I p).normalize (R p) A B f = SameLeviFamily.normalizedValue K S π I R p A B f
      rw [hf,map_zero,map_zero]
  rw [he Q hQ U hU,he P hP Q hQ,he P hP U hU]
  exact hm P (sub hP) Q (sub hQ) U (sub hU)

end SourceQuotients
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
