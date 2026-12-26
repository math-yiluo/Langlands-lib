import Langlands.Endoscopy.CoTempered.InitialSorting
import Langlands.Endoscopy.CoTempered.InitialNestedProof
import Langlands.Representation.Classification.AdjacentUnlinkedSegmentSwapProof
import Langlands.Representation.Classification.SegmentLinkageOrientationProof
import Mathlib.Data.List.Sort

/-! # Sorting segments with upper endpoint zero -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification Langlands.Classification.SegmentCenter
open InitialOrdering SmoothRep
open scoped Classical

universe g r i o w t v k l
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring
namespace InitialSorting

private theorem no_precedence {p : ℕ} [Fact p.Prime] {F : PadicField.{g} p}
    {D : F.TopologicalData} {Δ Γ : D.Segment.{max g r,g}}
    (hΔ : HasCenter Δ ((1 - (Δ.length : ℝ))/2)) (hΓ : HasCenter Γ ((1 - (Γ.length : ℝ))/2)) :
    ¬ Δ.Precedes Γ := by
  intro h
  obtain ⟨j,_,hb⟩ := h.2
  unfold HasCenter at hΔ hΓ
  rw [hb, PadicField.TopologicalData.CuspidalDatum.twist_twist] at hΓ
  have he := Δ.base.strictAnti_scalarUniformizerNorm_twist.injective (hΔ.trans hΓ.symm)
  have hs : (j : ℝ) + Γ.length = Δ.length := by linarith
  have ht : j + Γ.length = Δ.length := by exact_mod_cast hs
  exact h.1.2.1 (PadicField.TopologicalData.Segment.support_subset_of_base_shift hb (by omega))

/-- Segments with upper endpoint zero cannot be linked, even when their
cuspidal labels are not known to agree. -/
theorem unlinked {p : ℕ} [Fact p.Prime] {F : PadicField.{g} p}
    {D : F.TopologicalData} {Δ Γ : D.Segment.{max g r,g}}
    (hΔ : HasCenter Δ ((1 - (Δ.length : ℝ))/2)) (hΓ : HasCenter Γ ((1 - (Γ.length : ℝ))/2)) :
    ¬ Δ.IsLinked Γ := by
  intro h
  exact h.precedes_or_precedes.elim (no_precedence hΔ hΓ) (no_precedence hΓ hΔ)

private theorem sort_preserves {X : Type*} (x : X → ℤ) (P : List X → Prop)
    (swap : ∀ u v a b, x b < x a → P (u ++ a :: b :: v) → P (u ++ b :: a :: v))
    (l : List X) (hp : P l) : ∃ m : List X, m.Pairwise (fun a b => x a ≤ x b) ∧ P m := by
  let R := fun a b => x a ≤ x b
  have insert (t : List X) (a : X) (u : List X) (h : P (u ++ a :: t)) :
      P (u ++ t.orderedInsert R a) := by
    induction t generalizing u with
    | nil => exact h
    | cons b t ih =>
      by_cases hab : x a ≤ x b
      · simpa [List.orderedInsert,R,hab] using h
      have h' := swap u t a b (lt_of_not_ge hab) h
      simpa [List.orderedInsert,R,hab] using ih (u ++ [b]) (by simpa using h')
  have sort (t u : List X) (h : P (u ++ t)) : P (u ++ t.insertionSort R) := by
    induction t generalizing u with
    | nil => exact h
    | cons a t ih =>
      apply insert (t.insertionSort R) a u
      simpa using ih (u ++ [a]) (by simpa using h)
  exact ⟨l.insertionSort R,List.pairwise_insertionSort (fun a b => x a ≤ x b) l,sort l [] hp⟩

variable {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {G H : LocalGroup.{g}} {m : HalfMultisegment Λ} {Y : SmoothRep.{0,g,max g r} ℂ H.X}

private theorem center {p : ℕ} [Fact p.Prime] {F : PadicField.{g} p} {D : F.TopologicalData}
    {Δ : D.Segment.{max g r,g}} {a : HalfSegment Λ} (ha : a ∈ S.opposite m)
    (hm : InitialNested.Nested m) (hc : HasCenter Δ ((a.mid : ℝ)/2)) (hl : Δ.length = (a.len : ℕ)) :
    HasCenter Δ ((1 - (Δ.length : ℝ))/2) := by
  obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp ha
  have h : -(s.mid : ℝ) = 1 - (s.len : ℕ) := by
    have he : (s.mid : ℝ) + 1 = (s.len : ℕ) := by exact_mod_cast hm s hs
    linarith
  change HasCenter Δ (((-s.mid : ℤ) : ℝ) / 2) at hc
  change Δ.length = (s.len : ℕ) at hl
  rw [Int.cast_neg,h,← hl] at hc
  exact hc

private theorem interchange {L : S.Induced G H (S.opposite m)} {a b : HalfSegment Λ}
    {xs : List (HalfSegment Λ)} (P : Pair L Y a b xs) (hm : InitialNested.Nested m)
    (ha : a ∈ S.opposite m) (hb : b ∈ S.opposite m) :
    Nonempty (Representation.Equiv (induced L Y) (induced P.R Y)) := by
  let := P.prime
  let := P.D.topology
  have hu := unlinked (center ha hm P.left P.first) (center hb hm P.right P.second)
  obtain ⟨e⟩ := Langlands.Classification.adjacentUnlinkedSegmentSwap.{g,r}
    P.F P.D P.n P.C P.heads P.j P.bound hu
  exact ⟨(P.before.trans (equivOfIso (P.outer.mapIso e))).trans P.after⟩

/-- Sort the opposite multisegment while keeping the full residual representation. -/
theorem reorder (hm : InitialNested.Nested m) (hp : Pairs S G H (S.opposite m) Y)
    (L : S.Induced G H (S.opposite m)) :
    ∃ R : S.Induced G H (S.opposite m), Monotone (fun j => (R.seg j).mid) ∧
      Nonempty (Representation.Equiv (induced L Y) (induced R Y)) := by
  let P (xs : List (HalfSegment Λ)) := ∃ R : S.Induced G H (S.opposite m),
    List.ofFn R.seg = xs ∧ Nonempty (Representation.Equiv (induced L Y) (induced R Y))
  have swap (u v : List (HalfSegment Λ)) (a b : HalfSegment Λ) (hlt : b.mid < a.mid)
      (h : P (u ++ a :: b :: v)) : P (u ++ b :: a :: v) := by
    obtain ⟨R,he,⟨e⟩⟩ := h
    obtain ⟨Q⟩ := hp R u v a b he hlt
    have hs : (↑(u ++ a :: b :: v) : Multiset _) = S.opposite m := by
      rw [← he,← Fin.univ_val_map,R.enum]
    obtain ⟨e'⟩ := interchange Q hm (by rw [← hs]; simp) (by rw [← hs]; simp)
    exact ⟨Q.R,Q.order,⟨e.trans e'⟩⟩
  obtain ⟨xs,hx,R,he,eqv⟩ := sort_preserves HalfSegment.mid P swap (List.ofFn L.seg)
    ⟨L,rfl,⟨Representation.Equiv.refl _⟩⟩
  refine ⟨R,?_,eqv⟩
  rw [← he,List.pairwise_ofFn] at hx
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  exact hx h

end InitialSorting

/-- Conditional passage from an unsorted embedding to the ordered family, by
sorting the opposite segments, which end at zero. -/
theorem initialSorting : InitialSortingStatement.{g,r,i,o,w,t,v,k,l} := by
  intro order W V _ _ K B Λ S f G P J b y M hn D
  obtain ⟨R,hs,⟨e⟩⟩ := InitialSorting.reorder (InitialNested.insert D.insert hn) D.pairs D.L
  apply order
  exact ⟨D.M',D.insert,D.a,R,hs,D.Y,D.finite,D.adm,D.unitary,D.count,
    e.toIntertwiningMap.comp D.emb,e.injective.comp D.injective⟩

end Langlands.Endoscopy.CoTempered
