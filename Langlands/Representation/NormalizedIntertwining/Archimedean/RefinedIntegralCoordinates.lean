import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.NormalizedIntertwining.RefinementInversionCoordinates

/-!
# Coordinates of the archimedean intertwining integral under refinement

A block permutation and its refinement have the same Tits lift and inversion
radical. The coordinate reindexing preserves the product measure. These are
the geometric and measure-theoretic identifications for the comparison of
intertwining integrals in Mœglin–Waldspurger (1989), §I.10.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric MeasureTheory

variable {N : ℕ} (F : Type) [RCLike F]
  (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

/-- Refinement preserves the Weyl representative of the block permutation. -/
theorem refined_weylRepresentative :
    weylRepresentative F (B.flatten S) (refinedPermutation B S σ) =
      weylRepresentative F B σ :=
  congrArg (titsLift F) (refined_blockPermutation B S σ)

private theorem inversionPositionEquiv_val (q : InversionCoordinates B σ) :
    (inversionPositionEquiv B σ q).val = (Unnormalized.inversionCoordinatesEquiv B σ q).val := by
  rcases q with ⟨⟨⟨⟨i, j⟩, hij⟩, hσ⟩, a, b⟩
  rfl

private theorem inversionRadical_entry (x : InversionCoordinates B σ → F) (r s : Fin N) :
    inversionRadical F B σ x r s =
      if h : (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm then
        x ((inversionPositionEquiv B σ).symm ⟨(r, s), h⟩)
      else if r = s then 1 else 0 := by
  let e := Unnormalized.inversionCoordinatesEquiv B σ
  have hx : (fun c => (x ∘ e.symm) (e c)) = x := by
    funext c
    exact congrArg x (e.symm_apply_apply c)
  have he := inversionRadical_eq_inversionCoordinates_symm B σ F (x ∘ e.symm)
  change inversionRadical F B σ (fun c => (x ∘ e.symm) (e c)) = _ at he
  rw [hx] at he
  rw [he, inversionCoordinates_symm_entry]
  have hr : (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm ↔
      IsInversionRoot (B.blockPermutation σ⁻¹) (r, s) :=
    mem_permutationInversions_iff _ _ _
  by_cases h : (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm
  · rw [dite_eq_left h, dite_eq_left (hr.mp h)]
    apply congrArg x
    apply (inversionPositionEquiv B σ).injective
    apply Subtype.ext
    rw [inversionPositionEquiv_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [dite_eq_right h, dite_eq_right (fun h' => h (hr.mpr h'))]

/-- With the matrix-position reindexing, the two radicals have identical matrices. -/
theorem refined_inversionRadical (x : InversionCoordinates B σ → F) :
    inversionRadical F (B.flatten S) (refinedPermutation B S σ)
        (x ∘ refinedInversionCoordinatesEquiv B σ S) =
      inversionRadical F B σ x := by
  refine Matrix.GeneralLinearGroup.ext fun r s => ?_
  rw [inversionRadical_entry, inversionRadical_entry]
  have hpos : (r, s) ∈ permutationInversions N
      ((B.flatten S).blockPermutation (refinedPermutation B S σ)⁻¹).symm ↔
        (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm := by
    rw [refined_blockPermutation B S σ]
  by_cases h : (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm
  · rw [dite_eq_left (hpos.mpr h), dite_eq_left h]
    apply congrArg x
    change (inversionPositionEquiv B σ).symm _ = (inversionPositionEquiv B σ).symm _
    apply congrArg (inversionPositionEquiv B σ).symm
    apply Subtype.ext
    let e := inversionPositionEquiv (B.flatten S) (refinedPermutation B S σ)
    change (e (e.symm ⟨(r, s), hpos.mpr h⟩)).val = (r, s)
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · rw [dite_eq_right (fun h' => h (hpos.mp h')), dite_eq_right h]

variable [MeasurableSpace F]

omit [RCLike F] in
/-- The measurable reindexing from coarse to fine inversion coordinates. -/
def refinedInversionCoordinatesMeasurableEquiv :
    (InversionCoordinates B σ → F) ≃ᵐ
      (InversionCoordinates (B.flatten S) (refinedPermutation B S σ) → F) :=
  MeasurableEquiv.piCongrLeft (fun _ => F) (refinedInversionCoordinatesEquiv B σ S).symm

variable (μ : Measure F) [SigmaFinite μ] {E : Type*} [NormedAddCommGroup E]

omit [RCLike F] in
/-- The coordinate reindexing preserves the product of copies of the given measure. -/
theorem measurePreserving_refinedInversionCoordinates :
    MeasurePreserving (refinedInversionCoordinatesMeasurableEquiv F B S σ)
      (Measure.pi fun _ : InversionCoordinates B σ => μ)
      (Measure.pi fun _ : InversionCoordinates (B.flatten S) (refinedPermutation B S σ) => μ) :=
  measurePreserving_piCongrLeft (fun _ => μ) (refinedInversionCoordinatesEquiv B σ S).symm

private theorem refined_inversionRadical_piCongrLeft (x : InversionCoordinates B σ → F) :
    inversionRadical F (B.flatten S) (refinedPermutation B S σ)
        (refinedInversionCoordinatesMeasurableEquiv F B S σ x) =
      inversionRadical F B σ x := by
  rw [← refined_inversionRadical F B S σ x]
  congr 1
  funext c
  rw [refinedInversionCoordinatesMeasurableEquiv, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- Refinement preserves absolute integrability in the inversion coordinates. -/
theorem integrable_refined_inversionRadical_iff (φ : Langlands.GeneralLinear N F → E) :
    Integrable (fun y => φ (inversionRadical F (B.flatten S) (refinedPermutation B S σ) y))
        (Measure.pi fun _ => μ) ↔
      Integrable (fun x => φ (inversionRadical F B σ x)) (Measure.pi fun _ => μ) := by
  rw [← (measurePreserving_refinedInversionCoordinates F B S σ μ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, refined_inversionRadical_piCongrLeft]

/-- Refinement preserves the integral in the inversion coordinates. -/
theorem integral_refined_inversionRadical [NormedSpace ℝ E] (φ : Langlands.GeneralLinear N F → E) :
    ∫ y, φ (inversionRadical F (B.flatten S) (refinedPermutation B S σ) y)
        ∂(Measure.pi fun _ => μ) =
      ∫ x, φ (inversionRadical F B σ x) ∂(Measure.pi fun _ => μ) := by
  rw [← (measurePreserving_refinedInversionCoordinates F B S σ μ).integral_comp']
  simp only [refined_inversionRadical_piCongrLeft]

end Langlands.NormalizedIntertwining.Archimedean
