import Langlands.Stabilization.Descent.DescentRankSubstitution

/-! # Locating maximal components before substituting the lower terms -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Descent

open Global StableParameters GeometricCoefficients Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank DescentStrict

universe u

namespace DescentRank

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} {G B : Pinned F} {P : A.Parameters} {p : Pair P.source} {T : Triple G B}
  (hr : DescentRankStatement) (hb : NonstandardBoundStatement) (hs : DescentStrictStatement)

include hr hb hs in
theorem maximal_iff (h : Geometry P p T) (hpos : 0 < A.X.dimSC) :
    inductionBound T = A.X.dimSC ↔ Maximal P p T := by
  have cmp := hs hr hb
  constructor
  · intro he
    by_contra hn
    apply (not_lt_of_ge he.ge)
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < A.X.dimSC from hpos)).mpr
    intro i _
    obtain ⟨k, hk, hred⟩ := h.2 i
    rw [hb.1 _ k hk]
    rcases hred with hz | ⟨R, hf, hn', hfold⟩
    · simpa only [hz, mul_zero] using hpos
    obtain ⟨hle, heq⟩ := cmp.1 R hf hn'
    refine hle.lt_of_ne fun eq => hn ?_
    exact ⟨i, k, R, hk, hf, heq.mp eq, hfold (heq.mp eq)⟩
  · rintro ⟨i, k, R, hk, hf, hsat, _⟩
    refine (cmp.2 P p T h).1.antisymm ?_
    have eq := (cmp.1 R hf hsat.1.le).2.mpr hsat
    have hi : degree i * cost (scales T i) ≤ inductionBound T :=
      Finset.le_sup (f := fun j => degree j * cost (scales T j)) (Finset.mem_univ i)
    rwa [hb.1 _ k hk, eq] at hi

include hr hb hs in
theorem boundary (h : Geometry P p T) :
    (0 < A.X.dimSC → (inductionBound T = A.X.dimSC ↔ Maximal P p T) ∧
      (Maximal P p T → p.classOf ∈ P.exceptional)) ∧
    (inductionBound T < limit A.X ↔ ¬ A.X.QuasiSplitInner ∧
      (A.X.Particular → 0 < A.X.dimSC ∧ ¬ Maximal P p T)) := by
  obtain ⟨hle, hstrict⟩ := (hs hr hb).2 P p T h
  constructor
  · intro hpos
    have eq := maximal_iff hr hb hs h hpos
    exact ⟨eq, fun hm => Classical.byContradiction fun hn => (hstrict hpos hn).ne (eq.mpr hm)⟩
  unfold limit
  by_cases hq : A.X.QuasiSplitInner
  · simp [hq]
  rw [ite_eq_right hq]
  by_cases hp : A.X.Particular
  · rw [ite_eq_left hp]
    constructor
    · intro hlt
      have hpos := Nat.zero_lt_of_lt hlt
      exact ⟨hq, fun _ => ⟨hpos, fun hm => hlt.ne ((maximal_iff hr hb hs h hpos).mpr hm)⟩⟩
    · rintro ⟨_, hpart⟩
      obtain ⟨hpos, hn⟩ := hpart hp
      exact hle.lt_of_ne fun he => hn ((maximal_iff hr hb hs h hpos).mp he)
  rw [ite_eq_right hp]
  exact iff_of_true (Nat.lt_succ_of_le hle) ⟨hq, fun ht => (hp ht).elim⟩

end DescentRank

theorem descentRankSubstitution : DescentRankSubstitutionStatement.{u} := by
  intro hr hb hs hsub F _ _ V A P p
  refine ⟨fun {_ _} _ h => boundary hr hb hs h, ?_⟩
  intro M J _ r c hM h
  have hlt (j : J) : inductionBound (r j).T < limit A.X := by
    obtain ⟨hg, hq, hp⟩ := h j
    have bound := boundary hr hb hs hg
    refine bound.2.mpr ⟨hq, fun hpart => ?_⟩
    obtain ⟨hpos, he⟩ := hp hpart
    exact ⟨hpos, he.elim (fun hn hm => hn ((bound.1 hpos).2 hm)) id⟩
  exact ⟨hlt, hsub.2 M _ hM F V J r c hlt⟩

end Langlands.Stabilization.Descent
