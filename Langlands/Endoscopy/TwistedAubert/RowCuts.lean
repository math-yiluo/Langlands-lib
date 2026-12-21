import Langlands.Endoscopy.TwistedAubert.RowOrbits
import Langlands.Endoscopy.TwistedAubert.GeometricTrace

/-! # Fixed whole-column cells at a stable cut -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Finset
open scoped Classical
variable {n r m : ℕ} {B C : BlockShape n} {P : PairSizes n r}
  {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin C.length)}

namespace RowOrbits

def through (f : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ k, if k ≤ j then f k else 0

theorem through_injective : Function.Injective (through (m := m)) := by
  intro f g he
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj := congrFun he j
    unfold through at hj
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun k =>
      if k ≤ j then g k else 0) (mem_univ j), ite_eq_left le_rfl, ite_eq_left le_rfl] at hj
    have hs : (∑ k ∈ univ.erase j, if k ≤ j then f k else 0) =
        ∑ k ∈ univ.erase j, if k ≤ j then g k else 0 := by
      apply sum_congr rfl
      intro k hk
      split
      · next h => exact ih k (lt_of_le_of_ne h (mem_erase.mp hk).1)
      · rfl
    rw [hs] at hj
    exact Nat.add_right_cancel hj

theorem through_strict {f : Fin m → ℕ} (hf : ∀ j, 0 < f j) : StrictMono (through f) := by
  intro j k hjk
  apply sum_lt_sum
  · intro i _
    by_cases h : i ≤ j
    · rw [ite_eq_left h,ite_eq_left (h.trans hjk.le)]
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  · exact ⟨k, mem_univ _, by rw [ite_eq_right hjk.not_ge,ite_eq_left le_rfl]; exact hf k⟩

def leftCuts (s : Cuts n) := s.filter (fun i => i ≤ roots n i)

theorem recover {s : Cuts n} (hs : TwistedAubert.reflect s = s) : leftCuts s ∪ TwistedAubert.reflect (leftCuts s) = s := by
  have hr {i} (hi : i ∈ s) : roots n i ∈ s := by
    rw [← hs]
    exact mem_map.mpr ⟨i,hi,rfl⟩
  ext i
  simp only [leftCuts,TwistedAubert.reflect,mem_union,mem_filter,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro (⟨h,_⟩|⟨j,⟨h,_⟩,rfl⟩)
    · exact h
    · exact hr h
  · intro hi
    rcases le_total i (roots n i) with h|h
    · exact Or.inl ⟨hi,h⟩
    · have he : roots n (roots n i) = i := Fin.rev_involutive _
      exact Or.inr ⟨_,⟨hr hi,by rw [he]; exact h⟩,he⟩

/-- The successive left boundaries are the partial sums of the positive-side
row sizes. Stability recovers the remaining boundaries by reflection. -/
def FitsCut (D : RowOrbits C τ m) (s : Cuts n) : Prop :=
  ∃ h : (leftCuts s).card = m, ∀ j, ((leftCuts s).orderEmbOfFin h j).val + 1 =
    through (fun k => mass (A := C) D.index (some (k,true))) j

end RowOrbits

namespace PairSizes
open RowOrbits
variable (P : PairSizes n r) (x : Placement r m)

def placed (j : Fin m) : ℕ :=
  ∑ i, if ∃ b, x.val i = some (j,b) then P.dim i else 0

theorem placed_pos (j : Fin m) : 0 < P.placed x j := by
  obtain ⟨i,b,h⟩ := x.2 j
  exact sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i,mem_univ _,by rw [ite_eq_left ⟨b,h⟩]; exact P.pos i⟩

theorem width_eq_through : P.width x = through (P.placed x) := by
  funext j
  have he (k : Fin m) : (if k ≤ j then P.placed x k else 0) =
      ∑ i, if k ≤ j then (if ∃ b, x.val i = some (k,b) then P.dim i else 0) else 0 := by
    rw [sum_ite_irrel, sum_const_zero, placed]
  unfold width through
  simp_rw [he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases hx : x.val i with
  | none => simp
  | some p =>
    obtain ⟨k,b⟩ := p
    rw [sum_eq_single k]
    · simp
    · intro a _ h
      simp [Ne.symm h]
    · simp

theorem width_pos_of_placed (j : Fin m) : 0 < P.width x j := by
  rw [P.width_eq_through]
  exact sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨j,mem_univ _,by rw [ite_eq_left le_rfl]; exact P.placed_pos x j⟩

theorem left_ordered {s : Cuts n} (he : P.cuts x = s) (h : (leftCuts s).card = m) :
    ⇑(P.left x) = ⇑((leftCuts s).orderEmbOfFin h) := by
  apply orderEmbOfFin_unique h
  · intro j
    rw [← he]
    refine mem_filter.mpr ⟨mem_union_left _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩),?_⟩
    change (P.left x j).val ≤ (P.left x j).rev.val
    rw [Fin.val_rev]
    have hw : (P.left x j).val = P.width x j - 1 := rfl
    have := P.width_pos_of_placed x j
    have hb : 2 * P.width x j ≤ n := by
      apply le_trans _ P.fits
      apply Nat.mul_le_mul_left
      exact sum_le_sum fun i _ => by split <;> simp
    omega
  · intro i j hij
    change P.width x i - 1 < P.width x j - 1
    have hh : StrictMono (P.width x) := by
      rw [P.width_eq_through]
      exact through_strict (P.placed_pos x)
    have := P.width_pos_of_placed x i
    have := hh hij
    omega

end PairSizes

namespace ColumnOrbits
open RowOrbits
variable (L : ColumnOrbits B σ P) (D : RowOrbits C τ m) {s : Cuts n}

theorem balanced_iff_cuts (hs : TwistedAubert.reflect s = s) (hd : D.FitsCut s)
    (x : Placement r m) : Balanced D P x ↔ P.cuts x = s := by
  obtain ⟨h,hj⟩ := hd
  let f (k : Fin m) := mass (A := C) D.index (some (k,true))
  constructor
  · intro hb
    have he : P.placed x = f := funext hb
    have hl : P.left x = ((leftCuts s).orderEmbOfFin h).toEmbedding := by
      apply Function.Embedding.ext
      intro j
      apply Fin.ext
      change P.width x j - 1 = ((leftCuts s).orderEmbOfFin h j).val
      rw [P.width_eq_through,he,show through f j = _ from (hj j).symm,Nat.add_sub_cancel]
    rw [PairSizes.cuts,hl,map_orderEmbOfFin_univ,recover hs]
  · intro he
    suffices P.placed x = f from congrFun this
    apply through_injective
    rw [← P.width_eq_through]
    funext j
    have ho := congrFun (P.left_ordered x he h) j
    change P.width x j = through f j
    rw [show through f j = _ from (hj j).symm,← ho]
    change P.width x j = P.width x j - 1 + 1
    exact (Nat.sub_add_cancel (P.width_pos_of_placed x j)).symm

def atCut (P : PairSizes n r) (hs : TwistedAubert.reflect s = s) (hd : D.FitsCut s) :
    {x : Placement r m // Balanced D P x} ≃ P.AtCut s := by
  let e : {x : Placement r m // Balanced D P x} → P.AtCut s :=
    fun x => ⟨⟨⟨m,Nat.lt_succ_of_le x.val.bound⟩,x.val⟩,
      (balanced_iff_cuts D hs hd x.val).mp x.property⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · intro x y he
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
  · rintro ⟨⟨⟨k,hk⟩,x⟩,hx⟩
    change P.cuts x = s at hx
    have hc : k = m := by
      have hc : (leftCuts s).card = m := hd.choose
      rw [← hx] at hc
      exact (P.orbit_count x).symm.trans hc
    subst k
    exact ⟨⟨x,(balanced_iff_cuts D hs hd x).mpr hx⟩,rfl⟩

open Geometric

/-- Fixed double cosets with full source intersection, at one stable cut. -/
def fixedAtCut (hs : TwistedAubert.reflect s = s) (hd : D.FitsCut s)
    (u v : Equiv.Perm (Fin n))
    (hu : ∀ a, blockIndex B (u a) = σ (blockIndex B a))
    (hv : ∀ a, blockIndex C (v a) = τ (blockIndex C a)) :
    {w : WholeCell B C // weylDoubleCoset B C w.val =
      DoubleCoset.mk (blockWeyl C) (blockWeyl B) (v * w.val.val * u⁻¹)} ≃ P.AtCut s :=
  (L.fixedPlacements D u v hu hv).trans (atCut D P hs hd)

end ColumnOrbits
end Langlands.Endoscopy.TwistedAubert
