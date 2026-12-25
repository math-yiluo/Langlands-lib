import Langlands.Endoscopy.CoTempered.MixedStandard

/-! # Recovering the two ordinary parameters from the negative embedding -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter StandardParameter ECR ECR.NegativePacking
open scoped Classical
universe u g r i o w t v k a l s y z
namespace MixedStandard

private theorem repeated {U : Type w} (a : U) (n : ℕ) :
    Multiset.replicate n a = n • ({a} : Multiset U) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ,ih,add_smul,one_smul,add_comm,Multiset.singleton_add]

private theorem shape {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {q : W → ℕ → ℂ}
    (C : StarChain φ q) {Λ : Type l} (b : Λ) (Δ : Multiset (W × ℤ × ℕ)) :
    let D := Multiset.replicate (C.m - 2) (seg C b 0) + {seg C b (steps C)}
    Δ + (D.map (label C false) + D.map (label C true)).map initialLabel = MixedGamma.extendC C Δ := by
  dsimp only
  simp only [Multiset.map_add,Multiset.map_replicate,Multiset.map_singleton]
  simp only [repeated,MixedGamma.extendC,JacquetGamma.twists,initialLabel,label,seg,interval,steps,
    Bool.false_eq_true, ite_false, ite_true, Nat.cast_zero,add_zero,smul_add]
  ac_rfl

end MixedStandard
open MixedStandard

set_option maxHeartbeats 800000 in
/-- Read the tempered base and both families of opposite twists, including
when the last segment is itself a singleton. -/
theorem mixedStandard : MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} := by
  intro V grp top K B J Λ S R W inst ok c C hc b G π m τ P n π' dim ρ Δ X
  have pos : 0 < (C.d : ℤ) - 1 := by have := C.hd; omega
  have after : ∀ j, 0 < j → j ≤ steps C → count C j = 1 := by
    intro j hj he
    simp only [count,ite_eq_right hj.ne',ite_eq_left he]
  have hk : ∀ j, j ≤ steps C → 0 < count C j := by
    intro j hj
    rcases j.eq_zero_or_pos with rfl | h
    · simpa [count] using hc.2.2.1
    · rw [after j h hj]; exact Nat.one_pos
  have stop : count C (steps C+1) = 0 := by simp [count]
  have pack : NegativeStringResult (seg C b) (steps C) (count C) c.mark.hnt.m₀ m c.mark.hnt.τ₀ τ :=
    recoverHalf pos c.mark.hnt.standard₀ P.smaller P.exchange hk stop P.maximal P.embeds P.stop
      P.comp P.factors P.tail P.models P.unique
  have eq : c.mark.hnt.m₀ = m + (Multiset.replicate (C.m - 2) (seg C b 0) + {seg C b (steps C)}) := by
    simpa only [count,ite_true,Nat.sub_sub] using pack.one_after_first after
  have tail : X.tail τ = ⟨_,c.mark.ordinary.φ⟩ := (congrArg X.tail pack.tail.symm).trans X.current
  have small := X.smaller
  rw [tail] at small
  refine ⟨pack.tail,eq,pack.tail ▸ c.mark.hnt.tempered,small,?_⟩
  have pieces : negativeSegments (seg C b) (steps C) (count C) =
      Multiset.replicate (C.m - 2) (seg C b 0) + {seg C b (steps C)} :=
    add_left_cancel (pack.segments.symm.trans eq)
  have larger := initialFamilyShape_of_negativeString ρ pack (piece c) (label C false) (label C true)
    (by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := segment_mem hd
      exact X.direct j hj)
    (by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := segment_mem hd
      exact X.reflected j hj)
    (SimConj.refl _) c.mark.ordinary.decomposes small X.shape
  rw [pieces,shape] at larger
  exact larger

end Langlands.Endoscopy.CoTempered
