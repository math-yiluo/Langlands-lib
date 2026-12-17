import Langlands.Ngo.PrincipalGradingProof

/-! # Uniqueness of the principal triple with prescribed pinned sum -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

section Graded

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ}
  (g : Algebra.IsGradedSl2 A E F d)
  (hc : ringChar k = 0 ∨ 2 * d < ringChar k)

include g hc

/-- A degree-zero highest vector in the image of the raising operator vanishes. -/
private theorem zero_of_raised_highest (hs : Algebra.Sl2CompletelyReducible E F)
    {x y : V} (hx : x ∈ A 0) (he : E x = 0) (hy : E y = x) : x = 0 := by
  have hef : E (F x) = 0 := by simpa [he] using g.comm 0 x hx
  have hf : F x = 0 := Submodule.disjoint_def.mp (g.disjoint_ker_raise hc
    (by decide : (0 : ℤ) - 1 < 0)) _ (g.lower 0 x hx) hef
  let W := LinearMap.ker E ⊓ LinearMap.ker F
  have hE : W.map E ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearMap.mem_ker.mp hz.1]
    exact W.zero_mem
  have hF : W.map F ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearMap.mem_ker.mp hz.2]
    exact W.zero_mem
  obtain ⟨U, hU, hu, _⟩ := hs W hE hF
  refine Submodule.disjoint_def.mp hU.disjoint x ⟨he, hf⟩ ?_
  have hym : y ∈ W ⊔ U := by rw [hU.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨z, hz, t, ht, rfl⟩ := Submodule.mem_sup.mp hym
  rw [← hy, map_add, LinearMap.mem_ker.mp hz.1, zero_add]
  exact hu (Submodule.mem_map_of_mem ht)

/-- A highest vector of weight `-2` vanishes if `2 * (d + 1)` is below
any positive characteristic. No homogeneity of the vector is assumed. -/
private theorem zero_of_highest_neg_two
    (hc' : ringChar k = 0 ∨ 2 * (d + 1) < ringChar k)
    {y : V} (he : E y = 0) (hw : E (F y) - F (E y) = (-2 : k) • y) : y = 0 := by
  let T := E * F - F * E + (2 : k) • (1 : Module.End k V)
  have hz : T y = 0 := by
    change E (F y) - F (E y) + (2 : k) • y = 0
    rw [hw, neg_smul, neg_add_cancel]
  have hy : y ∈ LinearMap.ker E := he
  rw [g.ker_raise_eq_iSup hc] at hy
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).mp hy
  have hT (n : ℕ) : T (f n) = (2 * ((n : k) + 1)) • f n := by
    change E (F (f n)) - F (E (f n)) + (2 : k) • f n = _
    rw [g.comm _ _ (hf n).1, Int.cast_natCast, ← add_smul, mul_add, mul_one]
  change T (∑ n ∈ f.support, f n) = 0 at hz
  rw [map_sum] at hz
  have hind : iSupIndep (fun n : ℕ ↦ A n) := g.independent.comp Nat.cast_injective
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind f.support
    (fun n ↦ T (f n)) (fun n _ ↦ by rw [hT]; exact (A _).smul_mem _ (hf n).1) hz
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  by_cases hnd : d < n
  · have hm : f n ∈ A n := (hf n).1
    rwa [g.bounded _ (by omega), Submodule.mem_bot] at hm
  have hnz : 2 * ((n : k) + 1) ≠ 0 := by
    simpa using Algebra.IsGradedSl2.cast_ne_zero hc' (j := 2 * (n + 1)) (by omega) (by omega)
  have htn := hzero n hn
  rw [hT] at htn
  exact (smul_eq_zero.mp htn).resolve_left hnz

end Graded

/-- The pinned sum determines both entries of the principal triple. -/
theorem principalTriple : PrincipalTripleStatement.{u} := by
  intro k _ G _ p hc
  obtain ⟨h₀, _, g, _, hs⟩ := principalGrading k G p hc
  have uniq (h f : Additive (lieKernel G k)) (ht : IsPrincipalTriple p h f) :
      h = principalH p ∧ f = principalMinus p := by
    obtain ⟨hm, _, he, hf, hef, hempty⟩ := ht
    obtain ⟨hm₀, _, he₀, hf₀, hef₀, hempty₀⟩ := h₀
    have hh : h = principalH p := by
      apply sub_eq_zero.mp
      apply zero_of_raised_highest g hc.sl2_bound hs (y := f - principalMinus p)
      · rw [principalGrade, ite_eq_left rfl]
        exact Submodule.sub_mem _ hm hm₀
      · change ⁅principalPlus p, h - principalH p⁆ = 0
        rw [← lie_skew, sub_lie, he, he₀, sub_self, neg_zero]
      · change ⁅principalPlus p, f - principalMinus p⁆ = h - principalH p
        rw [lie_sub, hef, hef₀]
    subst hh
    refine ⟨rfl, ?_⟩
    rcases isEmpty_or_nonempty p.rootIndex with hroot | hroot
    · exact (hempty hroot).trans (hempty₀ hroot).symm
    obtain ⟨i⟩ := hroot
    have hb := natAbs_height_add_one_le_coxeterBound p.base i
    have hc' : ringChar k = 0 ∨ 2 * (coxeterBound p.base - 1 + 1) < ringChar k :=
      hc.imp_right fun h => by omega
    apply sub_eq_zero.mp
    apply zero_of_highest_neg_two g hc.sl2_bound hc'
    · change ⁅principalPlus p, f - principalMinus p⁆ = 0
      rw [lie_sub, hef, hef₀, sub_self]
    · simp only [LieAlgebra.ad_apply]
      rw [← lie_lie, hef₀, lie_sub, hf, hf₀, smul_sub]
  refine ⟨⟨(principalH p, principalMinus p), h₀, ?_⟩, ?_⟩
  · rintro ⟨h, f⟩ ht
    obtain ⟨hh, hf⟩ := uniq h f ht
    exact Prod.ext hh hf
  · intro h f
    refine ⟨uniq h f, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact h₀

end Langlands.Ngo
