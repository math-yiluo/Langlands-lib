import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalSystem

/-! # Separating out the self summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe e

theorem principalSystem : PrincipalSystemStatement.{e} := by
  intro F _ _ X P E B hb
  have selfMem (S : Finset (FinitePlace F)) : Sum.inl () ∈ (P.system B).active S :=
    Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self _)
  have hm (S) (f : X.Level S) (y : B.Tests) :
      (P.system B).Matching S f (P.extend B (includeLevel f) y) ↔ B.Matching S f y := by
    constructor
    · exact fun h j hj => h (.inr j) (Finset.inr_mem_disjSum.mpr hj)
    · rintro h (⟨⟩|j) hj
      · exact DFunLike.congr_fun P.orbital (includeLevel f)
      · exact h j (Finset.inr_mem_disjSum.mp hj)
  refine ⟨⟨?_,?_,?_⟩,hm,?_⟩
  · rintro (⟨⟩|j)
    · exact P.lifts
    · exact hb.lifts j
  · rintro S hS (⟨⟩|j) hj
    · exact P.level S hS
    · exact hb.level S hS j (Finset.inr_mem_disjSum.mp hj)
  · rintro S hS f (⟨⟩|j) hj
    · exact absurd (selfMem S) hj
    · exact hb.inactive S hS f j (fun h => hj (Finset.inr_mem_disjSum.mpr h))
  intro Q q I A C ha
  have rows (S) (g : (P.system B).Tests) :
      (∑ j ∈ (P.system B).active S, (P.system B).iota j •
        ((P.system B).M j).classTerm q (P.rows B A C j (g j))) =
      Finsupp.mapDomain q (A (g (.inl ()))) +
        ∑ j ∈ B.active S, B.iota j • (B.M j).classTerm q (C j (g (.inr j))) := by
    simp only [PrincipalMatching.system,Finset.sum_disjSum,Finset.sum_singleton,
      PrincipalMatching.rows, Sum.elim_inl, Sum.elim_inr, HeckeMatching.classTerm,
      P.classes,Function.comp_id,one_smul]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h S hS f y hy
    have eq := h S hS f _ ((hm S f y).mpr hy)
    rw [rows] at eq
    rw [LinearMap.sub_apply,Finsupp.mapDomain_sub,sub_eq_iff_eq_add,add_comm]
    exact eq
  · intro h S hS f g hg
    have hself : P.M.orbital (includeLevel f) = X.stable (g (.inl ())) := hg _ (selfMem S)
    rw [P.orbital] at hself
    have eq := h S hS f (fun j => g (.inr j)) fun j hj => hg _ (Finset.inr_mem_disjSum.mpr hj)
    rw [LinearMap.sub_apply,Finsupp.mapDomain_sub,sub_eq_iff_eq_add,add_comm] at eq
    rw [rows,← ha _ _ hself]
    exact eq
  · intro c S f y
    simp only [Selected.weighted, PrincipalMatching.system,Finset.sum_disjSum,
      Finset.sum_singleton,PrincipalMatching.rows,PrincipalMatching.extend,
      Sum.elim_inl,Sum.elim_inr,P.classes,Function.comp_id,one_mul]
    rfl

end Langlands.Endoscopy.GlobalPacket.Exhaustion
