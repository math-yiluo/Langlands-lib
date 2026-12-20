import Langlands.Endoscopy.Tempered.WeakLeviTests
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # From real packet surjectivity to tests for Levi isolation -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe i s v l j x y f h r u k a z

theorem weakLeviTests : WeakLeviTestsStatement.{i,s,v,l,j,x,y,f,h,r,u,k,a,z} := by
  intro I _ B M V _ P cover X e T
  refine ⟨?_, ?_, ?_⟩
  · intro b c hbc
    apply e.injective
    by_contra hne
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one Bit (sub_ne_zero.mpr hne)
    have he := DFunLike.congr_fun hbc (Multiplicative.ofAdd d)
    change Packet.parityCharacter (d (e b)) = Packet.parityCharacter (d (e c)) at he
    rw [map_sub, sub_eq_iff_eq_add] at hd
    rw [hd, Packet.parityCharacter.map_add_eq_mul] at he
    by_cases hz : d (e c) = 0 <;> norm_num [Packet.parityCharacter, hz] at he
  · intro ξ
    obtain ⟨m, hm⟩ := cover ξ.toAdd
    refine ⟨m, ∏ w, T.scalar w (m w), Finset.prod_ne_zero_iff.mpr (fun w _ => T.nonzero w _), ?_⟩
    intro b
    let χ := Signs.coord (M := M) e b
    change (∏ w, T.scalar w (m w) * χ (Multiplicative.ofAdd ((P w).pull (m w)))) =
      (∏ w, T.scalar w (m w)) * χ ξ
    rw [Finset.prod_mul_distrib, ← map_prod, ← ofAdd_sum, hm]
    rfl
  · intro F D A hA ht
    have hr : D.RealizesLevi (T.tests e) := by
      intro t
      obtain ⟨t', ht'⟩ := ht t
      refine ⟨t', fun b => ?_⟩
      rw [ht' b]
      exact Finset.prod_congr rfl (fun w _ => hA w b (t w))
    refine ⟨hr, ?_⟩
    intro hf p q hp g k' hg t
    obtain ⟨t', ht'⟩ := hr t
    obtain ⟨z', hz⟩ := hf p q hp g k' hg t'
    refine ⟨z', fun b => ?_⟩
    rw [← ht' b]
    exact hz b

end Langlands.Endoscopy.Tempered.WeakGlobalization
