import Langlands.Endoscopy.CoTempered.SwapLabels
import Langlands.Endoscopy.Parameter.BlockConjugacy
import Mathlib.Data.Finsupp.Multiset

/-! # Swapped block multiplicities and the good family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open scoped Classical

universe u v w i g r o
namespace SwapLabels

/-- The natural coefficients of the character sum record the full multiset. -/
private theorem recover {α β : Type*} (f : α → β → ℂ) (hf : LinearIndependent ℂ f)
    {s t : Multiset α} (h : ∀ z, (s.map (fun b => f b z)).sum = (t.map (fun b => f b z)).sum) :
    s = t := by
  have eval (l : Multiset α) (z : β) : Finsupp.linearCombination ℕ f l.toFinsupp z =
      (l.map fun b => f b z).sum := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, map_add, Finsupp.linearCombination_single,
        one_smul, Pi.add_apply, ih]
  have eq : s.toFinsupp = t.toFinsupp := (hf.restrict_scalars' ℕ) (by
    funext z
    rw [eval, eval, h])
  exact Multiset.ext.mpr fun a => DFunLike.congr_fun eq a

/-- The good occurrences are precisely what remains after filtering both halves
of the paired part out of the block multiset. -/
private theorem select_good {C : ECR.Catalog.{u,v,w}} (P : ECR.Parameter.{u,v,w,i} C)
    (p : C.Block → Prop) [DecidablePred p] (hp : ∀ b, p b ↔ C.goodType P.group b) :
    P.blocks.filter p = Finset.univ.val.map P.block := by
  have h₁ : P.bad.filter p = 0 := by
    exact Multiset.filter_eq_nil.mpr fun b hb h => (P.other b hb).1 ((hp b).mp h)
  have h₂ : (P.bad.map C.dualConj).filter p = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro b hb h
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact (P.other a ha).2 ((hp _).mp h)
  have h₃ : (Finset.univ.val.map P.block).filter p = Finset.univ.val.map P.block := by
    apply Multiset.filter_eq_self.mpr
    intro b hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (hp _).mpr (P.good j)
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.filter_add, h₁, h₂, h₃,
    zero_add, add_zero]

end SwapLabels
open SwapLabels

/-- Recover all swapped block multiplicities and match good occurrences by label. -/
theorem swapLabels : SwapLabelsStatement.{u,v,w,i,g,r,o} := by
  intro V _ _ K B x φ s y eq hx hy ex ind
  have inv : Function.Involutive s := by
    intro b
    apply ind.injective
    funext ⟨⟨w,a⟩,z⟩
    exact (ex.trace (s b) w a z).trans (ex.trace b w z a)
  have dim (b : B.C.Block) : B.C.dim (s b) = B.C.dim b := by
    have h := ex.trace b 1 1 1
    change Matrix.trace (((B.block x.G x.field_eq (s b)).val 1).val) =
      Matrix.trace (((B.block x.G x.field_eq b).val 1).val) at h
    simpa using h
  have blocks : (B.P x).blocks.map s = (B.P y).blocks := by
    obtain ⟨ρ,hr,tr⟩ := hx.1
    obtain ⟨σ,hs,ts⟩ := hy.1
    have h : aClassOf (swapRep σ) = aClassOf ρ :=
      (congrArg swapClass hs).trans (eq.trans hr.symm)
    obtain ⟨g,hg⟩ := Quotient.exact h
    apply recover _ ind
    rintro ⟨⟨w,a⟩,z⟩
    have ht : Matrix.trace (σ.val ((w,a),z)).val = Matrix.trace (ρ.val ((w,z),a)).val := by
      have he : g * σ.val ((w,a),z) = ρ.val ((w,z),a) * g := hg ((w,z),a)
      rw [← Matrix.trace_units_conj g, ← Units.val_mul, he, ← Units.val_mul, mul_inv_cancel_right]
    rw [tr, ts] at ht
    rw [Multiset.map_map]
    refine Eq.trans ?_ ht.symm
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => ex.trace b w a z)
  have group : (B.P x).group = (B.P y).group :=
    B.unique ((B.group_eq x).trans (B.group_eq y).symm)
  let p := B.C.goodType (B.P x).group
  have hp (b) : (p ∘ s) b ↔ B.C.goodType (B.P x).group b :=
    ⟨fun h => inv b ▸ ex.good (s b) h, ex.good b⟩
  have hq (b) : p b ↔ B.C.goodType (B.P y).group b := by
    unfold p
    rw [group]
  have hs : Finset.univ.val.map (s ∘ (B.P x).block) = Finset.univ.val.map (B.P y).block := by
    rw [← select_good _ p hq, ← blocks, Multiset.filter_map, select_good _ _ hp, Multiset.map_map]
  obtain ⟨e,label⟩ := exists_equiv_of_map_univ_eq _ _ hs
  refine ⟨inv, dim, blocks, e, label, ?_, ?_⟩
  · intro j k
    change (B.P x).block j = (B.P x).block k ↔ (B.P y).block (e j) = (B.P y).block (e k)
    rw [label, label, Function.comp_apply, Function.comp_apply, s.injective.eq_iff]
  · intro j
    change B.C.dim ((B.P x).block j) = B.C.dim ((B.P y).block (e j))
    rw [label, Function.comp_apply, dim]

end Langlands.Endoscopy.CoTempered
