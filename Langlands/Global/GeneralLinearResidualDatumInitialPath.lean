import Langlands.Global.GeneralLinearResidualDatumRegularGaps
import Langlands.Global.GeneralLinearResidualDatumSegmentAlignment
import Langlands.Global.GeneralLinearResidualDatumIntervalDescent

/-! # Starting the interval deformation in the Gram convergence cone -/
noncomputable section
open Langlands.Analysis MeasureTheory NumberField Set
open scoped NNReal
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

variable {b : ℕ}
namespace HeightIntervalChart

/-- A sequence of separated bases joined at every movable singleton by a segment. -/
def IsSingletonPath (D : HeightIntervalChart b) (X : ℕ → D.Centre) (A η : ℝ) : Prop :=
  (∀ t, D.IsAdmissibleCentre (X t) t A η ∧ D.SeparatedModHalf (X t) univ) ∧
  ∀ j : Fin D.k, D.m j = 1 → (∃ h, h ≠ j) →
    ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (c r : ℝ),
      D.IsSingletonSegment (X j.val) u j c r ∧ X (j.val + 1) = D.segmentCentre (X j.val) u r

theorem IsSingletonPath.mono {D : HeightIntervalChart b} {X : ℕ → D.Centre} {A B η : ℝ}
    (H : D.IsSingletonPath X B η) (h : A ≤ B) : D.IsSingletonPath X A η :=
  ⟨fun t => ⟨⟨fun i j hij hi => h.trans_lt ((H.1 t).1.1 i j hij hi), (H.1 t).1.2⟩,
    (H.1 t).2⟩, H.2⟩

end HeightIntervalChart

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
    {g : Fin C.l → (Fin b → ℂ) → ℂ}
local notation "Y" => (Fin b → ℝ)

omit [CompactSpace (AdeleQuotient F)] in
/-- The chain may start arbitrarily far into the convergence cone. The two highest
levels both have every ordered gap large, since the tail has size at most one. -/
theorem exists_regularPath (hb : 0 < b) (R A η : ℝ) (hη : 0 < η) :
    ∃ X : ℕ → DatumCentreSpace d, (datumSingletonChart d hb).IsSingletonPath X A η ∧
      ∀ t, b ≤ t + 1 → C.RegularAt R (C.centreEquiv.symm (X t)) := by
  obtain ⟨B, hB⟩ := C.exists_gap_regularAt R
  obtain ⟨X, hX⟩ : ∃ X, (datumSingletonChart d hb).IsSingletonPath X (max A B) η :=
    (datumSingletonChart d hb).exists_singletonSegments (max A B) η hη
  refine ⟨X, hX.mono (le_max_left _ _), fun t ht => hB _ ?_⟩
  intro i j hij
  exact (le_max_right A B).trans_lt ((hX.1 t).1.1 i j hij (by omega))

/-- A common path and a positive Haar factor work for the entire family of test
functions and for every Weyl summand. -/
theorem exists_initialPath (hb : 0 < b) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) (hg : ∀ i, C.HasBlockContinuation φ i (g i))
    (A η : ℝ) (hη : 0 < η) :
    ∃ (X : ℕ → DatumCentreSpace d) (c : ℝ≥0),
      (datumSingletonChart d hb).IsSingletonPath X A η ∧ 0 < c ∧
      ∀ t, b ≤ t + 1 → C.Regular (C.centreEquiv.symm (X t)) ∧
        ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
          C.IntegrableInitialKernel φ f (X t) ∧ C.averagedPairing hc φ f (X t) =
            (c : ℂ) • (datumSingletonChart d hb).groupedEntry (X t) (C.blockSum hc f g) := by
  obtain ⟨R, hR⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨T, hT⟩ := C.exists_blockSum_initial hc hb hg
  obtain ⟨X, hX, hreg⟩ := C.exists_regularPath hb (max R T) A η hη
  obtain ⟨c, hc', he⟩ := C.exists_initialPlane_scale hb hc
  refine ⟨X, c, hX, hc', fun t ht => ?_⟩
  obtain ⟨hr, hint⟩ := hR (X t) ((hreg t ht).mono (le_max_left _ _))
  refine ⟨hr, fun f hf hs => ⟨hint hf hs, ?_⟩⟩
  obtain ⟨hi, hsum⟩ := he (hint hf hs)
  rw [hT (X t) ((hreg t ht).mono (le_max_right _ _)) f hi]
  exact hsum

end DatumGramContour

variable (F)
/-- It suffices to deform the continued sum along paths with prescribed gap and
cluster bounds. The deformation may begin with the last singleton already in the tail. -/
theorem HasHigherDatumContourExpansion.of_initialPath
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
        ∃ (g : Fin C.l → (Fin b → ℂ) → ℂ) (A η : ℝ),
          (∀ i, C.HasBlockContinuation φ i (g i)) ∧ 0 < η ∧
          ∀ X : ℕ → DatumCentreSpace d, (datumSingletonChart d (by omega)).IsSingletonPath X A η →
            ∃ t, b ≤ t + 1 ∧ (datumSingletonChart d (by omega)).groupedEntry (X t) (C.blockSum hc f g) ∈
              intervalGramSpan b (HasCommonDatumClass F S)) :
    HasHigherDatumContourExpansion F a := by
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc
  obtain ⟨g, A, η, hg, hη, hmem⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc
  obtain ⟨X, c, hX, _, hinit⟩ := C.exists_initialPath hc (by omega) hS hφ hg A η hη
  obtain ⟨t, ht, hm⟩ := hmem X hX
  obtain ⟨hr, hi⟩ := hinit t ht
  obtain ⟨hint, he⟩ := hi f hf hs
  refine ⟨X t, hr, hint, ?_⟩
  rw [he]
  exact Submodule.smul_mem _ _ hm

end Langlands.Global.GeneralLinearResidual
