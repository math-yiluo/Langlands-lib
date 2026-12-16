import Langlands.Global.GeneralLinearResidualDatumInitialPath
import Langlands.Global.GeneralLinearResidualDatumBaseChange

/-! # Strictly ordered singleton paths -/
noncomputable section
open Langlands.Analysis MeasureTheory NumberField Set
open scoped NNReal
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
namespace HeightIntervalChart
variable (D : HeightIntervalChart b)

/-- At every level the real centres decrease strictly, even within the cluster. -/
def IsOrderedPath (X : ℕ → D.Centre) (A η : ℝ) : Prop :=
  D.IsSingletonPath X A η ∧ ∀ t, StrictAnti (X t).val

theorem exists_orderedPath (A η : ℝ) (hη : 0 < η) :
    ∃ X, D.IsOrderedPath X A η := by
  obtain ⟨M, hM⟩ := (Set.finite_range D.m).bddAbove
  obtain ⟨X, hanti, hX, hstep⟩ := D.exists_orderedAdmissibleCentres (max A M) (min η (1 / 2)) (by positivity)
  refine ⟨X, ⟨fun t => ⟨⟨fun i h hih hi => (le_max_left _ _).trans_lt ((hX t).1.1 i h hih hi),
    fun i h hi hh => ((hX t).1.2 i h hi hh).trans_le (min_le_left _ _)⟩, (hX t).2⟩, ?_⟩, hanti⟩
  intro j hj hne
  obtain ⟨u, c, r, hu, hc, hr, he, hdir, _⟩ := hstep j hne
  refine ⟨u, c, r, ⟨hu, hc, hr, hj, hdir, (hX j.val).2,
    max A M, min η (1 / 2), fun i => ?_, min_le_right _ _, (hX j.val).1, ?_⟩, he⟩
  · exact le_max_of_le_right (by exact_mod_cast hM (Set.mem_range_self i))
  · rw [segmentCentre, ← he]
    exact (hX _).1

variable {D} {X : ℕ → D.Centre} {A η : ℝ}

theorem IsOrderedPath.strictAnti_segment (H : D.IsOrderedPath X A η) (t u : ℕ) {x : D.Centre}
    (hx : x ∈ segment ℝ (X t) (X u)) : StrictAnti x.val := by
  obtain ⟨p, q, hp, hq, he, rfl⟩ := hx
  intro i j hij
  change p * (X t).val j + q * (X u).val j < p * (X t).val i + q * (X u).val i
  rcases hp.eq_or_lt with h | h
  · have hq' : 0 < q := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (H.2 t hij).le hp)
      (mul_lt_mul_of_pos_left (H.2 u hij) hq')
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (H.2 t hij) h)
      (mul_le_mul_of_nonneg_left (H.2 u hij).le hq)

/-- The closing segment can reach the boundary of the ordered chamber. -/
theorem IsOrderedPath.closing (H : D.IsOrderedPath X A η) (hη : 0 < η) {x : D.Centre}
    (hx : x ∈ segment ℝ 0 (X 0)) : Antitone x.val ∧ D.IsAdmissibleCentre x 0 A η := by
  have hzero : D.IsAdmissibleCentre 0 0 A η := by
    refine ⟨fun i _ _ hi => (Nat.not_lt_zero i.val hi).elim, ?_⟩
    intro i j _ _
    simpa using hη
  refine ⟨?_, (D.convex_admissibleCentres 0 A η).segment_subset hzero (H.1.1 0).1 hx⟩
  obtain ⟨p, q, _, hq, _, rfl⟩ := hx
  rw [smul_zero, zero_add]
  exact fun _ _ hij => mul_le_mul_of_nonneg_left ((H.2 0).antitone hij) hq

end HeightIntervalChart

namespace DatumGramContour
open CuspidalPairPoles (IsTrivialOnSplitCentre)
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
    {g : Fin C.l → (Fin b → ℂ) → ℂ}
local notation "Y" => (Fin b → ℝ)

/-- Start at level `b - 1` of a strictly ordered path inside the Gram cone. -/
theorem exists_orderedInitialPath (hb : 0 < b) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) (hg : ∀ i, C.HasBlockContinuation φ i (g i))
    (A η : ℝ) (hη : 0 < η) :
    ∃ (X : ℕ → DatumCentreSpace d) (c : ℝ≥0),
      (datumSingletonChart d hb).IsOrderedPath X A η ∧ 0 < c ∧
      C.Regular (C.centreEquiv.symm (X (b - 1))) ∧
      ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        C.IntegrableInitialKernel φ f (X (b - 1)) ∧ C.averagedPairing hc φ f (X (b - 1)) =
          (c : ℂ) • (datumSingletonChart d hb).groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
  obtain ⟨R, hR⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨T, hT⟩ := C.exists_blockSum_initial hc hb hg
  obtain ⟨B, hB⟩ := C.exists_gap_regularAt (max R T)
  obtain ⟨X, hX⟩ := (datumSingletonChart d hb).exists_orderedPath (max A B) η hη
  have hreg := hB (X (b - 1)) fun i j hij =>
    (le_max_right A B).trans_lt ((hX.1.1 (b - 1)).1.1 i j hij (by change i.val < b - 1; omega))
  obtain ⟨c, hc', he⟩ := C.exists_initialPlane_scale hb hc
  obtain ⟨hr, hint⟩ := hR _ (hreg.mono (le_max_left _ _))
  refine ⟨X, c, ⟨hX.1.mono (le_max_left _ _), hX.2⟩, hc', hr, fun f hf hs => ⟨hint hf hs, ?_⟩⟩
  obtain ⟨hi, hsum⟩ := he (hint hf hs)
  rw [hT _ (hreg.mono (le_max_right _ _)) f hi]
  exact hsum

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
