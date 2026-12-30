import Langlands.Endoscopy.GlobalPacket.Exhaustion.DiscreteRange

/-! # Discrete presentations and the paired branch -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open Langlands.Global Langlands.Automorphic Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL Classification.Late
universe u

variable {F : Type} [Field F] [NumberField F] {N : ℕ}
  {E : Type} [Field E] [NumberField E] [Algebra F E] {c : E ≃+* E}
  [CompactSpace (AdeleQuotient E)] {A : CuspidalData.{u}} {T : Target F N E c}

private theorem embedBlock_injective (j : CuspidalEmbedding c A) : Function.Injective j.block := by
  rintro ⟨m,x,n⟩ ⟨m',y,n'⟩ h
  have hm : m = m' := congrArg Block.m h
  have hn : n = n' := congrArg Block.n h
  subst m' n'
  have he : j.incl m x = j.incl m y := by
    simpa only [CuspidalEmbedding.block, Block.mk.injEq, heq_eq_eq, true_and, and_true] using h
  rw [(j.incl m).injective he]

private theorem presented_elliptic (S : Source T A) (ψ : LinearParameters A N)
    (h : S.Admissible ψ) : Elliptic A ψ.val.val := by
  obtain ⟨a⟩ := h
  rw [← a.parameter_eq]
  change Elliptic A (a.blocks.sum.map S.j.block)
  refine ⟨a.blocks.support.nodup.map (embedBlock_injective S.j), ?_⟩
  intro b hb
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hb
  exact S.j.block_fixed b

private theorem unique_presentation (S : Source T A) (ψ : LinearParameters A N) :
    Subsingleton (S.Presentation ψ) := by
  constructor
  rintro ⟨⟨s,hs⟩,hd,hp,hf⟩ ⟨⟨t,ht⟩,he,hq,hg⟩
  have h : s.val.map S.j.block = t.val.map S.j.block :=
    congrArg (fun x : LinearParameters A N => x.val.val) (hp.trans hq.symm)
  have hst : s = t := Finset.val_injective (Multiset.map_injective (embedBlock_injective S.j) h)
  subst t
  rfl

theorem discreteRange : DiscreteRangeStatement.{u} := by
  intro F _ _ N E _ _ _ c _ A T S ψ
  have h := presented_elliptic S ψ
  refine ⟨h, unique_presentation S ψ, ?_, fun hp hd => hp.1 (h hd), ?_, ?_, ?_⟩
  · by_cases hd : S.Admissible ψ
    · exact .inl hd
    · exact .inr ((em (S.Proper ψ)).imp_right fun hp => ⟨hd,hp⟩)
  · intro a
    unfold Target.multiplicity
    split <;> decide
  · intro b hb hd
    have hn := Multiset.nodup_of_le hb (h hd).1
    exact (Multiset.nodup_cons.mp hn).1 (Multiset.mem_singleton_self b)
  · exact fun b hb hn hd => hn ((h hd).2 b hb)

namespace Source

/-- The test sum consists of a block and its dual, including the case of equality. -/
def pairedParameter (A : CuspidalData.{u}) (b : Block A.Class) (h : b.degree + b.degree = N) :
    LinearParameters A N := by
  refine ⟨⟨b ::ₘ {dualBlock A b}, ?_⟩, ?_⟩
  · simp only [degree, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    exact h
  · have hh : dualBlock A (dualBlock A b) = b := by
      simp only [dualBlock, A.involutive b.m b.label]
    simp only [SelfDual, dual, Multiset.map_cons, Multiset.map_singleton, hh]
    exact Multiset.cons_swap _ _ 0

/-- Repeated fixed blocks and exchanged pairs both lie in the proper branch
when the embedding permits the empty residual sum. -/
theorem paired_proper (S : Source T A) (b : Block A.Class) (h : b.degree + b.degree = N)
    (he : T.Fits S.seed ∅) : S.Proper (pairedParameter A b h) := by
  refine ⟨?_, {b}, ∅, by simp, ?_, he⟩
  · intro hell
    change Elliptic A (b ::ₘ {dualBlock A b}) at hell
    have hb := hell.2 b (Multiset.mem_cons_self _ _)
    exact (Multiset.nodup_cons.mp hell.1).1 (Multiset.mem_singleton.mpr hb.symm)
  · change b ::ₘ {dualBlock A b} = _
    simp [dual]

end Source

/-- Even total dimension is insufficient for doubling. A single length four
block and lengths one and three have the same total dimension. -/
theorem even_target_examples (T : Target F 4 E c) (ht : T.outer = true)
    (μ : FixedClass c 1) :
    let b : ℕ+ → Block (FixedClass c) := fun n => ⟨1,μ,n⟩
    let s : Blocks c := ⟨{b 4}, by simp⟩
    let t : Blocks c := ⟨{b 1,b 3}, by simp⟩
    degree s.sum = 4 ∧ degree t.sum = 4 ∧ T.multiplicity s = 2 ∧ T.multiplicity t = 1 := by
  intro b s t
  have hne : b 1 ≠ b 3 := fun h => (by decide : (1 : ℕ+) ≠ 3) (congrArg Block.n h)
  have hs : ∀ i : s.Index, Even i.val.degree := by
    rintro ⟨i,hi⟩
    have he : i = b 4 := Finset.mem_singleton.mp hi
    subst i
    exact ⟨2,rfl⟩
  have ht' : ¬ ∀ i : t.Index, Even i.val.degree := by
    intro h
    have hodd : Even 1 := h ⟨b 1, Finset.mem_insert_self _ _⟩
    simp at hodd
  refine ⟨?_, ?_, ?_, ?_⟩
  · change degree ({b 4} : FormalSum (FixedClass c)) = 4
    rw [degree, Multiset.map_singleton, Multiset.sum_singleton]
    rfl
  · change degree ({b 1,b 3} : Finset (Block (FixedClass c))).val = 4
    rw [Finset.insert_val_of_notMem (by simpa using hne), Finset.singleton_val,
      degree, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    rfl
  · exact ite_eq_left ⟨ht,hs⟩
  · exact ite_eq_right (fun h => ht' h.2)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
