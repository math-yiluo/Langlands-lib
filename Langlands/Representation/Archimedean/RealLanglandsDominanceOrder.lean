import Langlands.Representation.Archimedean.RealLanglandsConstituentDominance
import Langlands.Representation.Archimedean.RealLanglandsRankOneReduction
import Langlands.Representation.Archimedean.PrincipalSeriesGramFormula
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.WellFoundedSet

/-! # Well-foundedness of strict Langlands dominance at fixed exponent support -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.LocalFactor.Archimedean GramFormula Set

private theorem exponentSupport_getElem (ds : List RealBlock) (j : ℕ)
    (hj : j < (realExponentSupport ds).length) :
    (realExponentSupport ds)[j] = realPositionExponent ds j := by
  induction ds generalizing j with
  | nil => simp [realExponentSupport] at hj
  | cons b ds ih =>
    cases b with
    | character c =>
      cases j with
      | zero => rfl
      | succ j => exact ih j (by simpa [realExponentSupport, realBlockSupport] using hj)
    | induced c =>
      rcases j with _ | _ | j
      · rfl
      · rfl
      · exact ih j (by simpa [realExponentSupport, realBlockSupport] using hj)

private theorem exponentSupport_eq_ofFn {n : ℕ} (ds : List RealBlock) (hd : realRank ds = n) :
    realExponentSupport ds = List.ofFn (fun j : Fin n => realPositionExponent ds j) := by
  apply List.ext_getElem
  · rw [length_realExponentSupport, List.length_ofFn, hd]
  · intro j h₁ h₂
    rw [exponentSupport_getElem, List.getElem_ofFn]

/-- Matching rank-matched position exponents up to permutation gives
permutation equivalence of their exponent supports. -/
theorem realExponentSupport_perm_of_positionExponent {n : ℕ} {ds es : List RealBlock}
    (hd : realRank ds = n) (he : realRank es = n) {w : Equiv.Perm (Fin n)}
    (h : ∀ j : Fin n, realPositionExponent es j = realPositionExponent ds (w j)) :
    (realExponentSupport es).Perm (realExponentSupport ds) := by
  rw [exponentSupport_eq_ofFn es he, exponentSupport_eq_ofFn ds hd,
    show (fun j : Fin n => realPositionExponent es j) =
      (fun j : Fin n => realPositionExponent ds j) ∘ w from funext h]
  exact w.ofFn_comp_perm _

private theorem length_realLanglandsExponentList (ds : List RealBlock) :
    (realLanglandsExponentList ds).length = realRank ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    simp only [realLanglandsExponentList, List.flatMap_cons, List.length_append,
      List.length_replicate, realRank_cons]
    rw [← ih]
    rfl

private def possibleExponents (s : List ℂ) : Set ℝ :=
  Complex.re '' {z | z ∈ s} ∪
    (fun p : ℂ × ℂ => (p.1.re + p.2.re) / 2) '' ({z | z ∈ s} ×ˢ {z | z ∈ s})

private theorem finite_possibleExponents (s : List ℂ) : (possibleExponents s).Finite :=
  (s.finite_toSet.image _).union ((s.finite_toSet.prod s.finite_toSet).image _)

private theorem realLanglandsExponent_mem_possible {s : List ℂ} {ds : List RealBlock}
    (h : (realExponentSupport ds).Perm s) {t : ℝ} (ht : t ∈ realLanglandsExponentList ds) :
    t ∈ possibleExponents s := by
  obtain ⟨b, hb, ht⟩ := List.mem_flatMap.mp ht
  have hb₁ (z : ℂ) (hz : z ∈ realBlockSupport b) : z ∈ s :=
    h.mem_iff.mp (List.mem_flatMap.mpr ⟨b, hb, hz⟩)
  cases b with
  | character c =>
    have ht' : t = c.exponent.re := by simpa [RealBlock.rank, realBlockExponent] using ht
    exact Or.inl ⟨c.exponent, hb₁ _ (by simp [realBlockSupport]), ht'.symm⟩
  | induced c =>
    have ht' : t = c.exponent.re := by simpa [RealBlock.rank, realBlockExponent] using ht
    let z := c.exponent + (c.weight.natAbs : ℂ) / 2
    let w := c.exponent - (c.weight.natAbs : ℂ) / 2
    refine Or.inr ⟨(z, w), ⟨hb₁ z (by simp [z, realBlockSupport]),
      hb₁ w (by simp [w, realBlockSupport])⟩, ?_⟩
    change (z.re + w.re) / 2 = t
    simp only [z, w, ht', Complex.add_re, Complex.sub_re]
    ring

/-- The lists of real blocks with a stipulated exponent support, up to permutation. -/
abbrev RealBlocksWithSupport (s : List ℂ) := {ds : List RealBlock // (realExponentSupport ds).Perm s}

private def possibleWord (s : List ℂ) (d : RealBlocksWithSupport s) : List (possibleExponents s) :=
  (realLanglandsExponentList d.val).attach.map
    (fun t => ⟨t.val, realLanglandsExponent_mem_possible d.prop t.prop⟩)

private theorem possibleWord_length (s : List ℂ) (d : RealBlocksWithSupport s) :
    (possibleWord s d).length = s.length := by
  simp only [possibleWord, List.length_map, List.length_attach, length_realLanglandsExponentList]
  exact (length_realExponentSupport d.val).symm.trans d.prop.length_eq

private theorem possibleWord_map_val (s : List ℂ) (d : RealBlocksWithSupport s) :
    (possibleWord s d).map Subtype.val = realLanglandsExponentList d.val := by
  simp only [possibleWord, List.map_map, Function.comp_def, List.attach_map_subtype_val]

/-- Strict dominance is well founded on parameter lists with any fixed
unordered position exponent support. -/
def RealLanglandsDominanceOrderStatement : Prop :=
  ∀ s : List ℂ, WellFounded (fun e d : RealBlocksWithSupport s =>
    RealLanglandsStrictlyBelow e.val d.val)

theorem realLanglandsDominanceOrder : RealLanglandsDominanceOrderStatement := by
  intro s
  let _ : Finite (possibleExponents s) := (finite_possibleExponents s).to_subtype
  let p (l : List (possibleExponents s)) (k : ℕ) : ℝ := ((l.map Subtype.val).take k).sum
  let S : Set (ℕ → ℝ) := p '' {l | l.length = s.length}
  have hS : S.Finite := (List.finite_length_eq (possibleExponents s) s.length).image p
  let f (d : RealBlocksWithSupport s) : S :=
    ⟨p (possibleWord s d), ⟨possibleWord s d, possibleWord_length s d, rfl⟩⟩
  have hF (d : RealBlocksWithSupport s) (k : ℕ) :
      (f d).val k = ((realLanglandsExponentList d.val).take k).sum := by
    change ((List.map Subtype.val (possibleWord s d)).take k).sum = _
    rw [possibleWord_map_val]
  refine Subrelation.wf (r := InvImage (· < ·) f) ?_
    (InvImage.wf f (hS.wellFoundedOn (r := (· < ·))))
  intro e d h
  change f e < f d
  refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
  · intro k
    rw [hF, hF]
    exact h.2.1 k
  · intro h'
    obtain ⟨k, hk⟩ := h.2.2
    have he : (f d).val k ≤ (f e).val k := h' k
    rw [hF, hF] at he
    exact (not_le_of_gt hk) he

end Langlands.Archimedean
