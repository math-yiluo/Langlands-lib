import Langlands.Global.GeneralLinearResidualDatumDominantBounds
import Langlands.Global.GeneralLinearResidualDatumPathResidues

/-! # Singleton contour expansion from estimates on the ordered chamber -/
noncomputable section
open Langlands.Analysis MeasureTheory Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
    {g : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ} {A η : ℝ}

section Uniqueness
variable {D : HeightIntervalChart b} {L : Fin D.k → PositiveRankCuspidalClass F}
    {X : ℕ → D.Centre} {j : Fin D.k} {h : ↥(D.joinTargets L j)} {v w : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

/-- A jump is independent of the parameterization and chart witnesses. -/
theorem IsPathJump.unique (H : C.IsPathJump hc g L X S f A η j h v)
    (H' : C.IsPathJump hc g L X S f A η j h w) : v = w := by
  obtain ⟨u, c, r, M, B, y, i, σ, hr, he, _, _, hB, _, _, rfl⟩ := H
  obtain ⟨u', c', r', M', B', y', i', σ', hr', he', _, _, hB', _, _, rfl⟩ := H'
  have hdisp : r • u = r' • u' := by
    apply (intervalCentreEuclideanEquiv D.m D.d D.hm).symm.injective
    rw [map_smul, map_smul]
    exact add_left_cancel (he.symm.trans he')
  have hlen := congrArg norm hdisp
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos M.hr, abs_of_pos M'.hr, M.hu, M'.hu,
    mul_one] at hlen
  subst r'
  have hu : u = u' := smul_right_injective (IntervalCentreEuclideanSpace D.m D.d) M.hr.ne' hdisp
  subst u'
  have hne := (HeightIntervalChart.mem_joinTargets.mp h.property).1.ne'
  have hc' := (M.hdir h.val hne).symm.trans (M'.hdir h.val hne)
  subst c'
  exact joinedBlockEntry_eq hB hB'

theorem IsPathResidueSum.unique {t : ℕ} {ht : t < D.k}
    (H : C.IsPathResidueSum hc g L X S f A η ht v)
    (H' : C.IsPathResidueSum hc g L X S f A η ht w) : v = w := by
  obtain ⟨J, hJ, rfl⟩ := H
  obtain ⟨K, hK, rfl⟩ := H'
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => (hJ i k).unique (hK i k)

end Uniqueness

variable (C S φ g) in
/-- Continuations of the initial coefficients controlled after clearing the
ordered difference-one factors for equal source labels. -/
def HasDominantContinuation : Prop :=
  (∀ i, C.HasBlockContinuation φ i (g i)) ∧ C.HasDominantBounds g (sourceLabels S)

variable {X : ℕ → DatumCentreSpace d}

/-- The path formula using only estimates on the closed chamber and local
holomorphy across its boundary. -/
theorem HasDominantBounds.path (hc : C.HasCorootChart)
    (H : C.HasDominantBounds g (sourceLabels S)) (hb : 0 < b)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η) (hη : η ≤ 1 / 2)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) {t : ℕ} (ht : t < b) :
    C.IsPathResidueSum hc g (D := datumSingletonChart d hb) (sourceLabels S) X S f A η ht
      ((datumSingletonChart d hb).groupedEntry (X t) (C.blockSum hc f g) -
        (datumSingletonChart d hb).groupedEntry 0 (C.blockSum hc f g)) := by
  have hclose := H.close hc hb (hX.2 0).antitone (fun p _ =>
    (le_abs_self _).trans (((hX.1.1 0).1.2 p.1 p.2 (Nat.zero_le _) (Nat.zero_le _)).le.trans hη)) hf hs
  obtain ⟨J, hJ, he⟩ := groupedEntry_eq_path_residues_of_close (HeightIntervalChart.singleton_labels S hb)
    hf hs hX.1 ht (fun _ => rfl) hclose (fun j z hz => H.tube hc hb (hX.strictAnti_segment _ _ hz))
  exact ⟨J, hJ, sub_eq_iff_eq_add'.mpr he⟩

end DatumGramContour

open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
variable (F)

/-- Under dominant continuation, only the combined jumps for repeated source
labels need to be placed in the interval Gram span. -/
theorem HasHigherDatumContourExpansion.of_dominantContinuation
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
        ∃ (g : Fin C.l → (Fin b → ℂ) → ℂ) (A η : ℝ),
          C.HasDominantContinuation S φ g ∧ 0 < η ∧ η ≤ 1 / 2 ∧
          (¬ Function.Injective (DatumGramContour.sourceLabels S) →
            ∀ X : ℕ → DatumCentreSpace d, (datumSingletonChart d (by omega)).IsOrderedPath X A η →
            ∀ v, C.IsPathResidueSum hc g (D := datumSingletonChart d (by omega)) (DatumGramContour.sourceLabels S)
              X S f A η (show b - 1 < b by omega) v → v ∈ intervalGramSpan b (HasCommonDatumClass F S))) :
    HasHigherDatumContourExpansion F a := by
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc
  obtain ⟨g, A, η, hg, hη, hsmall, hmem⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc
  have hb' : 0 < b := by omega
  obtain ⟨X, c, hX, _, hr, hinit⟩ := C.exists_orderedInitialPath hc hb' hS hφ hg.1 A η hη
  obtain ⟨hint, he⟩ := hinit f hf hs
  refine ⟨X (b - 1), hr, hint, ?_⟩
  rw [he]
  apply Submodule.smul_mem
  apply (Submodule.sub_mem_iff_left _ (C.blockSum_zero_mem hc hb' (by omega) hf hs hg.1)).mp
  have hres := hg.2.path hc hb' hX hsmall hf hs (show b - 1 < b by omega)
  by_cases hinj : Function.Injective (DatumGramContour.sourceLabels S)
  · rw [hres.eq_zero hinj]
    exact Submodule.zero_mem _
  · exact hmem hinj X hX _ hres

end Langlands.Global.GeneralLinearResidual
