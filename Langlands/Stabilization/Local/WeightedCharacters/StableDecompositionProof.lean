import Langlands.Stabilization.Local.WeightedCharacters.StableDecomposition
import Langlands.Stabilization.Local.WeightedCharacters.DecompositionProof

/-! # Independence of stable unramified descent at a common translate

The triple index identity for the full centres, commutativity and associativity
of stable descent at a common translate, and the resulting independence of the
stable values from the order and bracketing of the weights. -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.GMFamily Langlands.Stabilization.Local.Weighted

universe u v w

private lemma triple_index {Z : Type} [CommGroup Z] {L P I K : Subgroup Z}
    (hl : L ≤ P ⊓ K) (hp : P ≤ I) (hc : P ⊔ K = ⊤) :
    L.relIndex (P ⊓ K) * P.relIndex I = L.relIndex (I ⊓ K) := by
  have h : P.relIndex (I ⊓ K) = P.relIndex I := by
    rw [inf_comm, ← Subgroup.relIndex_sup_left, ← sup_inf_assoc_of_le K hp, hc, top_inf_eq]
  have hpk : (P ⊓ K).relIndex (I ⊓ K) = P.relIndex I := by
    simpa only [← inf_assoc, inf_of_le_left hp] using
      (Subgroup.inf_relIndex_right P (I ⊓ K)).trans h
  rw [← hpk, Subgroup.relIndex_mul_relIndex L (P ⊓ K) (I ⊓ K) hl (inf_le_inf hp le_rfl)]

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Λ : Type v} (S : UnramifiedSystem T E Λ) (y : T)

private lemma occurs_at (hy : ∀ l, QuotientGroup.mk y ∈ S.support l) (l : Λ)
    (b : ↥(S.pairs l)) : S.occurs l b (QuotientGroup.mk y) :=
  ⟨hy _, hy _⟩

private lemma pair_centres (hc : S.Compatible) (hy : ∀ l, QuotientGroup.mk y ∈ S.support l)
    {l i j : Λ} (h : (i, j) ∈ S.pairs l) :
    S.centreAt y l ≤ S.centreAt y i ⊓ S.centreAt y j ∧
    S.centreAt y i ⊔ S.centreAt y j = ⊤ := by
  have hb := hc.2 l ⟨(i, j), h⟩
  refine ⟨(hb.2.2.2 _ (S.occurs_at y hy _ _)).2, ?_⟩
  have hi := hc.1 i _ (hy i)
  have hj := hc.1 j _ (hy j)
  have ht : T ≤ S.centreAt y i ⊔ S.centreAt y j := by
    rw [← Subgroup.subgroupOf_eq_top]
    apply top_unique
    rw [← show S.A i ⊔ S.A j = ⊤ from hb.2.1]
    apply sup_le
    · exact fun _ hx => (le_sup_left : S.centreAt y i ≤ S.centreAt y i ⊔ S.centreAt y j)
        (hi.1 hx)
    · exact fun _ hx => (le_sup_right : S.centreAt y j ≤ S.centreAt y i ⊔ S.centreAt y j)
        (hj.1 hx)
  exact top_unique (hi.2.ge.trans (sup_le le_sup_left ht))

lemma centreAt_triple (hc : S.Compatible) (hy : ∀ l, QuotientGroup.mk y ∈ S.support l)
    (l p i j k : Λ) (ha : (p, k) ∈ S.pairs l) (hb : (i, j) ∈ S.pairs p) :
    (S.centreAt y l).relIndex (S.centreAt y p ⊓ S.centreAt y k) *
      (S.centreAt y p).relIndex (S.centreAt y i ⊓ S.centreAt y j) =
    (S.centreAt y l).relIndex (S.centreAt y i ⊓ S.centreAt y j ⊓ S.centreAt y k) := by
  obtain ⟨hl, ht⟩ := S.pair_centres y hc hy ha
  exact triple_index hl (S.pair_centres y hc hy hb).1 ht

variable [FiniteDimensional ℝ E]

private lemma stableFactorAt_eq (hc : S.Compatible) {l i j : Λ} (h : (i, j) ∈ S.pairs l) :
    S.stableFactorAt y l i j = measureFactor (S.relative i) (S.relative j) (S.relative l) /
      ((S.centreAt y l).relIndex (S.centreAt y i ⊓ S.centreAt y j) : ℝ) := by
  rw [stableFactorAt, descentE, ite_eq_left (hc.2 l ⟨(i, j), h⟩).1]
  rfl

variable [SemilatticeSup Λ]

lemma stableProductAt_comm (h : S.FullPairs) (hc : S.Compatible) (f g : Λ → ℂ) :
    S.stableProductAt y f g = S.stableProductAt y g f := by
  funext l
  let e : ↥(S.pairs l) ≃ ↥(S.pairs l) :=
    ⟨S.flipPair h l, S.flipPair h l, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨i, j⟩, hb⟩
  have hj : (j, i) ∈ S.pairs l := (e ⟨(i, j), hb⟩).property
  change (S.stableFactorAt y l i j : ℂ) * f i * g j = (S.stableFactorAt y l j i : ℂ) * g j * f i
  rw [S.stableFactorAt_eq y hc hb, S.stableFactorAt_eq y hc hj, factor_comm, inf_comm, mul_right_comm]

private lemma stableFactorAt_assoc (h : S.FullPairs) (hc : S.Compatible)
    (hy : ∀ l, QuotientGroup.mk y ∈ S.support l) {l p i j k : Λ}
    (ha : (p, k) ∈ S.pairs l) (hb : (i, j) ∈ S.pairs p) :
    S.stableFactorAt y l p k * S.stableFactorAt y p i j =
    S.stableFactorAt y l i (j ⊔ k) * S.stableFactorAt y (j ⊔ k) j k := by
  let t : S.LeftTriples l := ⟨⟨(p, k), ha⟩, ⟨(i, j), hb⟩⟩
  have ha' : (i, j ⊔ k) ∈ S.pairs l := (S.regroup h l t).1.property
  have hb' : (j, k) ∈ S.pairs (j ⊔ k) := (S.regroup h l t).2.property
  have hf : (j ⊔ k, i) ∈ S.pairs l := (S.flipPair h l ⟨(i, j ⊔ k), ha'⟩).property
  rw [S.stableFactorAt_eq y hc ha, S.stableFactorAt_eq y hc hb, S.stableFactorAt_eq y hc ha',
    S.stableFactorAt_eq y hc hb', div_mul_div_comm, div_mul_div_comm,
    ← Nat.cast_mul, ← Nat.cast_mul, S.centreAt_triple y hc hy _ _ _ _ _ ha hb,
    inf_comm (S.centreAt y i) (S.centreAt y (j ⊔ k)), S.centreAt_triple y hc hy _ _ _ _ _ hf hb',
    inf_comm _ (S.centreAt y i), inf_assoc]
  obtain ⟨hl, ht⟩ := (h.2 l p k).mp ha
  obtain ⟨he, hd⟩ := (h.2 p i j).mp hb
  rw [← he, h.1] at ht
  congr 1
  simp only [← hl, ← he, h.1]
  rw [mul_comm, measureFactor_assoc hd ht, sup_assoc, mul_comm]

lemma stableProductAt_assoc (h : S.FullPairs) (hc : S.Compatible)
    (hy : ∀ l, QuotientGroup.mk y ∈ S.support l) (f g k : Λ → ℂ) :
    S.stableProductAt y (S.stableProductAt y f g) k =
    S.stableProductAt y f (S.stableProductAt y g k) := by
  funext l
  unfold stableProductAt
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv (S.regroup h l) _ _ ?_
  rintro ⟨⟨⟨p, t⟩, ha⟩, ⟨⟨i, j⟩, hb⟩⟩
  change (S.stableFactorAt y l p t : ℂ) * ((S.stableFactorAt y p i j : ℂ) * f i * g j) * k t =
    (S.stableFactorAt y l i (j ⊔ t) : ℂ) * f i *
      ((S.stableFactorAt y (j ⊔ t) j t : ℂ) * g j * k t)
  have ht := congrArg Complex.ofReal (S.stableFactorAt_assoc y h hc hy ha hb)
  simp only [Complex.ofReal_mul] at ht
  linear_combination f i * g j * k t * ht

omit [SemilatticeSup Λ] in
lemma stableStep_at (hy : ∀ l, QuotientGroup.mk y ∈ S.support l) (f g : S.StableValues) :
    (fun l => S.stableStep f g l (QuotientGroup.mk y)) =
      S.stableProductAt y (fun l => f l (QuotientGroup.mk y)) (fun l => g l (QuotientGroup.mk y)) := by
  funext l
  unfold stableStep stableProductAt
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ite_eq_left (S.occurs_at y hy l b)]
  rfl

end UnramifiedSystem

theorem stableDecomposition_independent : StableDecompositionStatement.{u,v,w} := by
  intro Z _ T E _ _ _ Λ _ S h hc y hy
  refine ⟨S.centreAt_triple y hc hy, S.stableProductAt_comm y h hc,
    S.stableProductAt_assoc y h hc hy, ?_⟩
  intro I a b hab s l
  let ev := fun (t : WeightTree I) (p : Λ) => S.stable s t p (QuotientGroup.mk y)
  apply congrFun (a.eval_perm b hab ev (S.stableProductAt y) (S.stableProductAt_comm y h hc)
    (S.stableProductAt_assoc y h hc hy) ?_) l
  intro t r
  simp only [ev, UnramifiedSystem.stable]
  exact S.stableStep_at y hy _ _

end Langlands.Stabilization.Local.WeightedCharacters
