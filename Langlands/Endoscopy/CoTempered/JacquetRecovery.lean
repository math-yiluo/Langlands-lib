import Langlands.Endoscopy.CoTempered.JacquetInsertion

/-! # Recovery of the retained inducing data after a negative string -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.NegativePacking JacquetInsertion JacquetSegments
universe g r l s v w

variable {Λ : Type l} {G G' K K' : LocalGroup.{g}} {S : StandardModules.{g,r,l} Λ}
  {π : G.Irr.{g,r}} {π' : G'.Irr.{g,r}} {τ : K.Irr.{g,r}} {τ' : K'.Irr.{g,r}}
  {ρ : Λ} {d k n : ℕ} {m m' : HalfMultisegment Λ}

/-- Induction models and order data for a negative string. The representations
`π` and `τ'` belong to the original inducing group and to the smaller tempered
factor respectively. -/
structure JacquetRecovery (S : StandardModules.{g,r,l} Λ) (π : G.Irr.{g,r}) (τ' : K'.Irr.{g,r})
    (m' : HalfMultisegment Λ) (ρ : Λ) (d k n : ℕ) where
  ord : ℕ → ℕ
  start : ord 0 = k
  next : ∀ i, 0 < i → i ≤ n → ord i = 1
  stop : ord (n+1) = 0
  D : Family.{g,s} G
  exchange : Transpositions D
  maximal : ∀ i l, ¬ Occurs π (D 0 ((i+1,i+1) :: l))
  occurs : Occurs π (D 0 (word ord (n+1)))
  R : ℝ → Prop
  residual : Residual π (D (negativeSegments id n ord) []) n ord R
  w : List (HalfSegment Λ)
  t : List (HalfSegment Λ)
  compare : Comparison.{g,r,s,v,w,l} π (D (negativeSegments id n ord) []) (halfLine ρ)
    ((((d : ℤ)-1 : ℤ) : ℝ) / 2) R w t
  front : (w : Multiset (HalfSegment Λ)) = negativeSegments (seg ρ d) n ord
  rest : (t : Multiset (HalfSegment Λ)) = m'
  models : ∀ u : List (HalfSegment Λ), (u : Multiset (HalfSegment Λ)) = ↑(w ++ t) →
    (halfLine ρ).Ordered u → Nonempty (NegativePacking.Realizes S G K' τ' compare.C u)
  unique : ∀ (u z : HalfMultisegment Λ) (L L' : LocalGroup.{g}) (σ : L.Irr.{g,r}) (σ' : L'.Irr.{g,r}),
    S.IsStandardModule π u σ → S.IsStandardModule π z σ' →
    u = z ∧ (⟨L,σ⟩ : Σ H : LocalGroup.{g}, H.Irr.{g,r}) = ⟨L',σ'⟩

namespace JacquetRecovery

/-- Recover the common tempered factor and the retained multisegment, with the
strict bound needed to insert the removed segments into the opposite induction. -/
theorem recover (J : JacquetRecovery.{g,r,l,s,v,w} S π τ' m' ρ d k n)
    (hd : 1 < d) (hk : 0 < k) (hm : S.IsStandardModule π m τ) (hm' : S.IsStandardModule π' m' τ') :
    (⟨K',τ'⟩ : Σ H : LocalGroup.{g}, H.Irr.{g,r}) = ⟨K,τ⟩ ∧
    m = m' + removed ρ d k n ∧ Below ρ d m' := by
  have pos (i : ℕ) (hi : i ≤ n) : 0 < J.ord i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact J.start.symm ▸ hk
    · rw [J.next i h hi]; exact Nat.one_pos
  have packed : NegativeStringResult (seg ρ d) n J.ord m m'
      (⟨K,τ⟩ : Σ H : LocalGroup.{g}, H.Irr.{g,r}) ⟨K',τ'⟩ := by
    refine NegativePacking.recover J.exchange pos J.stop J.maximal J.occurs J.residual J.compare
      J.front J.rest (fun j _ => ⟨rfl,(endpoints ρ ((d : ℤ)-1) j).1⟩) ?_
    intro u he ho hq
    obtain ⟨M⟩ := J.models u he ho
    apply J.unique _ _ _ _ _ _ hm
    refine M.standard ?_ hm'.2.1 ho hq
    rw [he, ← Multiset.coe_add, J.front, J.rest]
    exact positive_add (show (0 : ℤ) < (d : ℤ)-1 by omega) hm'.1
  refine ⟨packed.tail.symm, segments packed J.start J.next, ?_⟩
  obtain ⟨decr,i,hi⟩ := J.exchange.embedding J.stop J.maximal J.occurs
  have hr := J.residual.reduced J.stop decr i hi
  have ht := smallStarts J.compare.opposite J.compare.ordered J.compare.embeds J.compare.head hr
  intro b hb
  rw [← J.rest] at hb
  exact ht b (Multiset.mem_coe.mp hb)

end JacquetRecovery
end Langlands.Endoscopy.CoTempered
