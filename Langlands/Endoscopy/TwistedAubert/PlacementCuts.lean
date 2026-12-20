import Langlands.Endoscopy.TwistedAubert.Placements
import Langlands.Endoscopy.TwistedAubert.GLTrace

/-! # The parabolic attached to a signed placement -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Finset
open scoped Classical

/-- Dimensions of the paired cuspidal columns. The remaining dimension
belongs to unpaired conjugate-self-dual columns. -/
structure PairSizes (n r : ℕ) where
  dim : Fin r → ℕ
  pos : ∀ i, 0 < dim i
  fits : 2 * ∑ i, dim i ≤ n

namespace PairSizes
variable {n r m : ℕ} (D : PairSizes n r) (x : Placement r m)

/-- Number of coordinates through row `j` on the left, with rows ordered
from the outside in. -/
def width (j : Fin m) : ℕ :=
  ∑ i, if ∃ k ≤ j, ∃ b, x.val i = some (k,b) then D.dim i else 0

private theorem width_pos (j : Fin m) : 0 < D.width x j := by
  obtain ⟨i,b,h⟩ := x.2 j
  unfold width
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨i,mem_univ _,by rw [ite_eq_left ⟨j,le_rfl,b,h⟩]; exact D.pos i⟩

private theorem width_le (j : Fin m) : 2 * D.width x j ≤ n := by
  apply le_trans _ D.fits
  apply Nat.mul_le_mul_left
  exact sum_le_sum fun i _ => by split <;> simp

private theorem width_strict : StrictMono (D.width x) := by
  intro j k hjk
  unfold width
  apply sum_lt_sum
  · intro i _
    split
    · next h =>
        obtain ⟨l,hl,b,hb⟩ := h
        rw [ite_eq_left ⟨l,hl.trans hjk.le,b,hb⟩]
    · exact Nat.zero_le _
  · obtain ⟨i,b,h⟩ := x.2 k
    refine ⟨i,mem_univ _,?_⟩
    rw [ite_eq_right,ite_eq_left ⟨k,le_rfl,b,h⟩]
    · exact D.pos i
    · rintro ⟨l,hl,c,hc⟩
      rw [h] at hc
      exact hjk.not_ge ((Prod.mk.inj (Option.some.inj hc)).1.symm ▸ hl)

def left : Fin m ↪ Fin (n-1) where
  toFun j := ⟨D.width x j - 1,by
    have := D.width_pos x j
    have := D.width_le x j
    omega⟩
  inj' := by
    intro i j h
    apply (D.width_strict x).injective
    have := D.width_pos x i
    have := D.width_pos x j
    have he : D.width x i - 1 = D.width x j - 1 := congrArg Fin.val h
    omega

private theorem left_le (j : Fin m) : D.left x j ≤ roots n (D.left x j) := by
  change (D.left x j).val ≤ (D.left x j).rev.val
  rw [Fin.val_rev]
  have hw : (D.left x j).val = D.width x j - 1 := rfl
  have := D.width_pos x j
  have := D.width_le x j
  omega

def cuts : Cuts n := (univ.map (D.left x)) ∪ reflect (univ.map (D.left x))

private theorem rev_rev (i : Fin (n-1)) : roots n (roots n i) = i := Fin.rev_involutive i

@[simp] theorem stable : reflect (D.cuts x) = D.cuts x := by
  let s := univ.map (D.left x)
  have hr : reflect (reflect s) = s := by
    ext i
    simp only [reflect,mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
      rwa [rev_rev]
    · exact fun hi => ⟨_,⟨i,hi,rfl⟩,rev_rev i⟩
  change reflect (s ∪ reflect s) = _
  rw [reflect,map_union]
  change reflect s ∪ reflect (reflect s) = s ∪ reflect s
  rw [hr,union_comm]

/-- A central cut, when present, is counted once. -/
@[simp] theorem orbit_count : ((D.cuts x).filter fun i => i ≤ roots n i).card = m := by
  have he : (D.cuts x).filter (fun i => i ≤ roots n i) = univ.map (D.left x) := by
    ext i
    simp only [cuts,mem_filter,mem_union,reflect,mem_map,mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨h,hi⟩
      rcases h with h | ⟨_,⟨j,rfl⟩,rfl⟩
      · exact h
      · rw [rev_rev] at hi
        exact ⟨j,le_antisymm (D.left_le x j) hi⟩
    · rintro ⟨j,rfl⟩
      exact ⟨.inl ⟨j,rfl⟩,D.left_le x j⟩
  rw [he,card_map,card_univ,Fintype.card_fin]

/-- Contributions of the fixed configurations assigned to one cut. -/
def contribution (s : Cuts n) (z : ℂ) : ℂ :=
  ∑ k ∈ range (r+1), ∑ y : Placement r k, if D.cuts y = s then z else 0

theorem total (z : ℂ) :
    ∑ s : Cuts n with reflect s = s,
      (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card * D.contribution s z =
        (-1 : ℂ)^r * z := by
  simp only [contribution,mul_sum]
  rw [sum_comm, ← Placement.alternating, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  have he (y : Placement r k) :
      (∑ s : Cuts n with reflect s = s, (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card *
        (if D.cuts y = s then z else 0)) = (-1 : ℂ)^k * z := by
    rw [sum_eq_single (D.cuts y)]
    · rw [orbit_count,ite_eq_left rfl]
    · intro s _ hne
      rw [ite_eq_right (Ne.symm hne),mul_zero]
    · exact fun h => (h (mem_filter.mpr ⟨mem_univ _,D.stable y⟩)).elim
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,Placement.count]
  ring

end PairSizes

namespace GLComplex
open Aubert Aubert.ActualCutComplex Aubert.Twisted BaseChange MeasureTheory HarmonicAnalysis
open GeneralLinear
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {D : E.TopologicalData} {n r : ℕ} (X : GLComplex.{u,v} D n)

abbrev termOp (s : Cuts n) : Module.End ℂ ((diagram D (action D X.A)).Obj s) :=
  cutOperator (diagram D (action D X.A)) (unsigned D X.θ X.A X.T X.ht X.m X.c) s

/-- Pass from a geometric expansion at each stable parabolic to the
standard module sign on the entire twisted Aubert complex. -/
theorem standard_sign (B : BlockShape n) (h : X.Supported B) (P : PairSizes n r) :
    letI := D.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure]
      (hA : IsAdmissible (action D X.A)) (f : SchwartzBruhat (GeneralLinear n E.Carrier)),
    (∀ s : Cuts n, reflect s = s →
      twistedDistribution μ (X.termRep s) (X.term_admissible s) (X.termOp s) f =
        P.contribution s (twistedDistribution μ (action D X.A) hA X.T.toLinearMap f)) →
    X.traceDiagram.alternating μ (B.length - 1) f =
      (-1 : ℂ)^r * twistedDistribution μ (action D X.A) hA X.T.toLinearMap f := by
  let := D.topology
  intro _ _ _ _ _ _ μ _ hA f hexp
  rw [X.trace_cuts B h μ f, ← P.total]
  apply sum_congr rfl
  intro s hs
  exact congrArg (_ * ·) (hexp s (mem_filter.mp hs).2)

end GLComplex
end Langlands.Endoscopy.TwistedAubert
