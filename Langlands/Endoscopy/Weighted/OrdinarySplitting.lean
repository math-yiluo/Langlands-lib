import Langlands.Endoscopy.Weighted.HeightBlock
import Langlands.Endoscopy.Weighted.LeviSplitting

/-! # Ordinary splitting on a Levi interval -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily Classical
open scoped RealInnerProductSpace

universe u v w s t x y

variable {ι : Type v} [Fintype ι] [PartialOrder ι] [OrderBot ι]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Realization of the interval from the fixed bottom Levi up to `L` in the
root arrangement for `L`. The indexing is by the same flats at all levels. -/
structure LeviRootRow (D : LeviSpaces ι E) (L : ι) where
  R : Finset E
  root : IsRootSet R
  levi : IsLeviSpace R (D.flat ⊥)
  center : centralSpace R = D.flat L
  interval : leviSpaces R (D.flat ⊥) = (Finset.univ.filter (· ≤ L)).image D.flat

namespace LeviRootRow

variable {D : LeviSpaces ι E} {L : ι} (T : LeviRootRow D L)

omit [FiniteDimensional ℝ E] in
theorem mem {A : ι} : D.flat A ∈ leviSpaces T.R (D.flat ⊥) ↔ A ≤ L := by
  simp [T.interval, D.injective.eq_iff]

/-- On the interval the spectral Jacobian is exactly the ordinary determinant. -/
theorem coeff {A B : ι} (ha : A ≤ L) (hb : B ≤ L) :
    dCoeff T.R (D.flat ⊥) (D.flat A) (D.flat B) = D.d L A B := by
  rw [LeviSpaces.d, ite_eq_left ⟨ha, hb⟩, dCoeff, T.center]
  rfl

/-- Reindex a weighted sum on the two flat variables. The comparison of
summands is required only at pairs with nonzero determinant. -/
theorem sum (f : Submodule ℝ E → Submodule ℝ E → ℂ) (g : ι → ι → ℂ)
    (h : ∀ A B, D.d L A B ≠ 0 → f (D.flat A) (D.flat B) = g A B) :
    (∑ U ∈ leviSpaces T.R (D.flat ⊥), ∑ V ∈ leviSpaces T.R (D.flat ⊥),
      (dCoeff T.R (D.flat ⊥) U V : ℂ) * f U V) =
      ∑ A, ∑ B, (D.d L A B : ℂ) * g A B := by
  rw [T.interval, Finset.sum_image D.injective.injOn]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases ha : A ≤ L
  · rw [ite_eq_left ha, Finset.sum_image D.injective.injOn, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hb : B ≤ L
    · rw [ite_eq_left hb, T.coeff ha hb]
      by_cases hd : D.d L A B = 0
      · simp [hd]
      rw [h A B hd]
    · simp [hb, LeviSpaces.d]
  · simp [ha, LeviSpaces.d]

/-- Descent of every face integral on one set of places to the prescribed
orbital integral for its Levi. This concerns just one factor at a time. -/
def Descends (B : HeightBlock (D.flat ⊥)) (J : ι → ℂ) : Prop :=
  ∀ A ≤ L, ∀ Q ∈ faces T.R (D.flat ⊥), faceSpace T.R (D.flat ⊥) Q = D.flat A →
    B.faceValue T.R (D.flat A) Q = J A

end LeviRootRow

/-- Ordinary splitting after the separate parabolic descents on each side
of a partition. The whole integral uses the total height on product classes. -/
def OrdinarySplittingStatement : Prop :=
  ∀ {Place : Type w} {ι : Type v} [Fintype ι] [PartialOrder ι] [OrderBot ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : PlacePartition Place) (D : LeviSpaces ι E) (T : ∀ L, LeviRootRow D L)
    (B : ι → HeightBlock.{u,s,t} (D.flat ⊥)) (C : ι → HeightBlock.{u,x,y} (D.flat ⊥))
    (J : Set Place → ι → ℂ),
    (∀ L, (B L).Admissible (T L).R) → (∀ L, (C L).Admissible (T L).R) →
    (∀ L, J P.whole L = (B L).total (T L).R (C L)) →
    (∀ L, (T L).Descends (B L) (J P.keep)) → (∀ L, (T L).Descends (C L) (J P.remove)) →
    SplitsOn P D.d J

end Langlands.Endoscopy.Weighted
