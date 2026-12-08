import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-!
# Scalar factors and coordinate measures for segment reversal

The inversions of simultaneous reversal are the inner inversions of the
segments. The normalizing factors and the Haar coordinate measure split over
these segments.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open MeasureTheory

variable {m : ℕ}

/-- The archimedean normalizing numerator and denominator for simultaneous
segment reversal are products of the corresponding inner factors. -/
def SegmentReversalScalarFactorsStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) (a : Fˣ)
    (m : ℕ) (k : Fin m → ℕ) (ds : ∀ i, Fin (k i + 1) → List S.Param)
    (v : ∀ i, Fin (k i + 1) → ℂ) (s : Fin m → ℂ),
    let p : Fin (∑ i, (k i + 1)) → ℂ := fun j =>
      let q := (segmentPosition k).symm j
      v q.1 q.2 + s q.1
    let d : Fin (∑ i, (k i + 1)) → List S.Param := fun j =>
      let q := (segmentPosition k).symm j
      ds q.1 q.2
    (normalizingNumerator S (segmentReversal k) d p =
      ∏ i, normalizingNumerator S Fin.revPerm (ds i) (v i)) ∧
    (normalizingDenominator S (segmentReversal k) d a p =
      ∏ i, normalizingDenominator S Fin.revPerm (ds i) a (v i))

theorem segmentReversalScalarFactors : SegmentReversalScalarFactorsStatement := by
  intro F _ _ S a m k ds v s p d
  have hp (i : Fin m) (j : Fin (k i + 1)) : p (segmentPosition k ⟨i, j⟩) = v i j + s i := by
    change v ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)).1
        ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)).2 +
      s ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)).1 = _
    rw [Equiv.symm_apply_apply]
  have hd (i : Fin m) (j : Fin (k i + 1)) : d (segmentPosition k ⟨i, j⟩) = ds i j := by
    change ds ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)).1
      ((segmentPosition k).symm (segmentPosition k ⟨i, j⟩)).2 = _
    rw [Equiv.symm_apply_apply]
  constructor
  · unfold normalizingNumerator
    rw [prod_segmentReversal_inversions]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
    rw [hd, hd, hp, hp, show 1 + (v i q.1 + s i) - (v i q.2 + s i) =
      1 + v i q.1 - v i q.2 by ring]
  · unfold normalizingDenominator
    rw [prod_segmentReversal_inversions]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
    rw [hd, hd, hp, hp, add_sub_add_right_eq_sub]

private theorem measurePreserving_piUncurry {I : Type*} {K : I → Type*}
    [Fintype I] [∀ i, Fintype (K i)] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)).symm
      (Measure.pi fun i => Measure.pi fun _ : K i => μ)
      (Measure.pi fun _ : Σ i, K i => μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)
  let μ₀ := Measure.pi fun i => Measure.pi fun _ : K i => μ
  refine ⟨e.symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  change (Measure.map e.symm μ₀) (Set.univ.pi s) = _
  rw [e.symm.map_apply (μ := μ₀) (Set.univ.pi s)]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h q => h q.1 q.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Read the reversal integration coordinates as one function per segment. -/
def segmentReversalCoordinateFunctions (F : Type) [MeasurableSpace F] (n k : Fin m → ℕ) :
    (InversionCoordinates (segmentShape n k) (segmentReversal k) → F) ≃ᵐ
      (∀ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm → F) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Σ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm => F)
    (segmentInversionCoordinatesEquiv n k).symm).trans
      (MeasurableEquiv.piCurry (fun (i : Fin m) (_ : InversionCoordinates
        (segmentRefinement n k i) Fin.revPerm) => F))

/-- Splitting the reversal coordinates preserves the product measure on all
scalar entries, with the original factor in each entry. -/
theorem measurePreserving_segmentReversalCoordinateFunctions {F : Type} [MeasurableSpace F]
    (n k : Fin m → ℕ) (μ : Measure F) [SigmaFinite μ] :
    MeasurePreserving (segmentReversalCoordinateFunctions F n k)
      (Measure.pi fun _ : InversionCoordinates (segmentShape n k) (segmentReversal k) => μ)
      (Measure.pi fun i => Measure.pi fun _ : InversionCoordinates (segmentRefinement n k i) Fin.revPerm => μ) :=
  (measurePreserving_piUncurry μ).symm.comp (measurePreserving_piCongrLeft
    (fun _ : Σ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm => μ)
    (segmentInversionCoordinatesEquiv n k).symm)

end Langlands.NormalizedIntertwining.Archimedean
