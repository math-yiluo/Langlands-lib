import Langlands.Endoscopy.Weighted.PrincipalOrders
import Langlands.Endoscopy.Weighted.DiagonalBranchList
import Langlands.Endoscopy.Weighted.DiagonalDiscriminantDegree
import Langlands.Endoscopy.Weighted.DiagonalRetainedOrder

/-! # Orders on the marked and closed branches of a diagonal model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField DiagonalPencil PrincipalOrders
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

namespace PrincipalOrders
variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- A nonnegative valuation on the chart, normalized on a maximal ideal. -/
def NormalizedAt (q : Ideal A) (v : AddValuation A (WithTop ℝ)) : Prop :=
  (∀ a, 0 ≤ v a) ∧ (∀ a ∈ q, 1 ≤ v a) ∧ ∃ y, v y = 1

variable {q : Ideal A} {v : AddValuation A (WithTop ℝ)}

omit [IsDedekindDomain A] in
theorem NormalizedAt.bound (h : NormalizedAt q v) (n : ℕ) {a : A} (ha : a ∈ q ^ n) :
    ((n : ℝ) : WithTop ℝ) ≤ v a := by
  induction n generalizing a with
  | zero => simpa using h.1 a
  | succ n ih =>
    rw [pow_succ] at ha
    rw [Nat.cast_succ, WithTop.coe_add, WithTop.coe_one]
    refine Submodule.mul_induction_on ha ?_ (fun b c hb hc => (le_min hb hc).trans (v.map_add b c))
    intro b hb c hc
    rw [v.map_mul]
    exact add_le_add (ih hb) (h.2.1 c hc)

theorem NormalizedAt.value_eq [q.IsMaximal] (h : NormalizedAt q v) {a : A} (ha : a ≠ 0) :
    v a = ((order a q : ℝ) : WithTop ℝ) := by
  have he : q = centre v h.1 := Ideal.IsMaximal.eq_of_le inferInstance
    (centre_isPrime v h.1).ne_top fun b hb => lt_of_lt_of_le zero_lt_one (h.2.1 b hb)
  obtain ⟨y, hy⟩ := h.2.2
  have hy' : y ∈ q := by rw [he]; exact show 0 < v y by rw [hy]; exact zero_lt_one
  have hq : q ≠ ⊥ := by
    intro hq
    rw [hq, Ideal.mem_bot] at hy'
    rw [hy', v.map_zero] at hy
    simp at hy
  let n := order a q
  have hm := mem_pow_iff ha (inferInstance : q.IsPrime) hq
  have hn : a ∈ q ^ n := (hm n).mpr le_rfl
  apply le_antisymm _ (h.bound n hn)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((q ^ n).span_singleton_le_iff_mem.mpr hn)
  have hJ' : ¬ J ≤ q := by
    intro hj
    apply Nat.not_succ_le_self n ((hm (n + 1)).mp ?_)
    rw [← Ideal.span_singleton_le_iff_mem, hJ, pow_succ]
    exact mul_le_mul_right hj _
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hJ'
  rw [he] at hb'
  have vb := le_antisymm (not_lt.mp (show ¬ 0 < v b from hb')) (h.1 b)
  have hmem : y ^ n * b ∈ Ideal.span {a} := by
    rw [hJ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hy' n) hb
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
  have hv := congrArg v hd
  rw [v.map_mul, v.map_mul, v.map_pow, hy, vb, add_zero, ← WithTop.coe_one,
    ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one] at hv
  exact (le_add_of_nonneg_right (h.1 d)).trans_eq hv.symm

end PrincipalOrders

universe u v
namespace RootInduction.DiagonalModel
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} {p : ℕ} {hx : J.Sections m x}

theorem retainedOrder_ideal (ha : B.lowerDiscriminant true hx ≠ 0) :
    B.retainedOrder hx = ((PrincipalOrders.order (B.lowerDiscriminant true hx)
      (B.twist.P.markedPoint true).basePlace : ℝ) : WithTop ℝ) := by
  let o := B.twist.P.markedPoint true
  let v := AddValuation.comap (B.twist.E.embed.comp o.baseSeries).toRingHom
    (algebraicExtensionAddValuation F (SeparableClosure F))
  unfold retainedOrder DiagonalTwist.localChart
  simp only [AlgHom.comp_apply]
  change v (B.lowerDiscriminant true hx) = _
  apply NormalizedAt.value_eq _ ha
  refine ⟨fun a => B.twist.E.integral (o.baseSeries a), ?_, B.twist.P.fixedParameter true, ?_⟩
  · intro a ha
    obtain ⟨f, hf⟩ := (o.baseSeries_dvd_iff a 1).mpr (by simpa using ha)
    change 1 ≤ algebraicExtensionAddValuation F (SeparableClosure F) (B.twist.E.embed (o.baseSeries a))
    rw [hf, pow_one, map_mul, AddValuation.map_mul, B.twist.E.parameter, WithTop.coe_one]
    exact le_add_of_nonneg_right (B.twist.E.integral f)
  · change algebraicExtensionAddValuation F (SeparableClosure F)
      (B.twist.E.embed (o.baseSeries (B.twist.P.fixedParameter true))) = 1
    rw [o.baseSeries_parameter, B.twist.E.parameter, WithTop.coe_one]

namespace ClosedBranch
variable {s : Bool} {Q : Ideal (B.twist.P.rationalPatch s)} [Q.IsMaximal]
    (C : B.ClosedBranch p s Q)

theorem value_eq {a : B.twist.P.deckFixed s} (ha : a ≠ 0) :
    algebraicExtensionAddValuation C.K (SeparableClosure C.K) (C.realization.chart a.val) =
      ((PrincipalOrders.order a (Q.under (B.twist.P.deckFixed s)) : ℝ) : WithTop ℝ) := by
  let R := B.twist.P.deckFixed s
  let v := AddValuation.comap (C.realization.chart.comp R.val).toRingHom
    (algebraicExtensionAddValuation C.K (SeparableClosure C.K))
  have : (Q.under R).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  suffices h : NormalizedAt (Q.under R) v from h.value_eq ha
  refine ⟨fun b => C.realization.integral b.val, ?_, C.realization.uniformizer⟩
  intro b hb
  have hp := (C.realization.centre b.val).mp hb
  have hr : C.realization.chart b.val ∈ Set.range (algebraMap C.K (SeparableClosure C.K)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    rw [C.realization.equivariant, b.property]
  obtain ⟨z, hz⟩ := hr
  change 1 ≤ algebraicExtensionAddValuation C.K (SeparableClosure C.K) (C.realization.chart b.val)
  rw [← hz] at hp ⊢
  by_cases h0 : z = 0
  · rw [h0, map_zero, AddValuation.map_zero]; exact le_top
  obtain ⟨n, hn⟩ : ∃ n : ℤ, FML.ord C.K z = (n : WithTop ℤ) := ⟨_, FML.ord_of_ne_zero C.K h0⟩
  rw [algebraicExtensionAddValuation_base_of_ord_eq C.K _ hn] at hp ⊢
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hp
  rw [← WithTop.coe_one, WithTop.coe_le_coe]
  have hn' : 0 < n := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ n by omega)

end ClosedBranch

namespace BranchList
variable (T : B.BranchList p hx)

theorem totalOrder (ha : B.lowerDiscriminant true hx ≠ 0) :
    PrincipalOrders.order (B.lowerDiscriminant true hx) (B.twist.P.markedPoint true).basePlace +
      (T.places.map (fun q => B.twist.P.closedDegree true (T.upper q) *
        PrincipalOrders.order (B.lowerDiscriminant true hx) q.val)).sum =
      m * B.twist.P.projectionDegree * Nat.card D.I := by
  let P := B.twist.P
  let o := (P.markedPoint true).basePlace
  let l := o :: T.places.map Subtype.val
  have : Infinite (P.deckFixed true) := Infinite.of_injective _ (P.injective_fixedProject true)
  have hl : l.Nodup := List.nodup_cons.mpr
    ⟨fun h => ((T.mem_lower o).mp h).2.2 rfl, T.lower_nodup⟩
  have hs (q : Ideal (P.deckFixed true)) (hq : q.IsMaximal) (hd : B.lowerDiscriminant true hx ∈ q) :
      q ∈ l := List.mem_cons.mpr (or_iff_not_imp_left.mpr fun h =>
        (T.mem_lower q).mpr ⟨hq, hd, h⟩)
  have hf (q : Ideal (P.deckFixed true)) (hq : q ∈ l) : Finite (P.deckFixed true ⧸ q) := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact Finite.of_surjective _ (P.markedBaseEquiv true).surjective
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
    rw [T.contracts z]
    exact (P.deckFrob_spec true (T.upper z)).finite_quotient
  have ho : Module.finrank B.k (B.twist.P.deckFixed true ⧸ o) = 1 :=
    (P.markedBaseEquiv true).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
  rw [← lowerDiscriminant_colength hx ha, colength_eq_sum B.k ha l hl hs hf]
  simp only [l, List.map_cons, List.sum_cons, ho, one_mul, List.map_map]
  refine congrArg₂ Nat.add rfl ?_
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply]
  rw [T.contracts q]
  rfl

end BranchList
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
