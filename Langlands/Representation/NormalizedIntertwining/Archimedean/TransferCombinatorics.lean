import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure

/-!
# Refining a block shape to singletons: permutations, Weyl representatives and coordinates

For a block shape `B` of `N` and a permutation `σ` of its blocks, the coordinate permutation
`τ = B.blockPermutation σ⁻¹` is a permutation of the blocks of the singleton shape of `N`. This
module compares the data of the archimedean intertwining integral of `(B, σ)` with those of
`(singletons N, τ)`: the Weyl representatives agree, the integrals over the inversion coordinates
agree, the permuted parameters correspond and the inversions of `τ` lie over inversions of `σ`.
See the paired Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape Langlands.Geometric MeasureTheory

/-- On the singleton shape, the block permutation of `e` is `e⁻¹`. -/
theorem singletons_blockPermutation {n : ℕ} (e : Equiv.Perm (Fin (singletons n).length)) :
    (singletons n).blockPermutation e = e⁻¹ := by
  refine Equiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ := e.surjective p
  have h := (singletons n).blockPermutation_index e q 0
  rw [singletons_index] at h
  rw [h]
  change _ = e.symm (e q)
  rw [Equiv.symm_apply_apply]
  exact singletons_index q 0

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The refinement of `σ` to the singleton shape of `N`: the coordinate permutation
`B.blockPermutation σ⁻¹`, moving block `j` of `B` onto block `σ j` of `σB`, read as a permutation
of the blocks of `singletons N`. -/
abbrev singletonPermutation : Equiv.Perm (Fin (singletons N).length) :=
  B.blockPermutation σ⁻¹

/-- The refined permutation has the same coordinate permutation as `σ`. -/
theorem singletons_blockPermutation_singletonPermutation :
    (singletons N).blockPermutation (singletonPermutation B σ)⁻¹ = B.blockPermutation σ⁻¹ := by
  rw [singletons_blockPermutation, inv_inv]

variable (F : Type) [RCLike F]

/-- The Weyl representative of the refined permutation is that of `σ`. -/
theorem weylRepresentative_singletonPermutation :
    weylRepresentative F (singletons N) (singletonPermutation B σ) = weylRepresentative F B σ := by
  unfold weylRepresentative
  rw [singletons_blockPermutation_singletonPermutation]

/-- The Library's archimedean `inversionRadical`, read through the inversion coordinates of
`τ = B.blockPermutation σ⁻¹`, is the element of `U ∩ τ U⁻ τ⁻¹` with these coordinates. -/
theorem inversionRadical_eq_inversionCoordinates_symm
    (X : InversionRoot (B.blockPermutation σ⁻¹) → F) :
    inversionRadical F B σ (fun c => X (Unnormalized.inversionCoordinatesEquiv B σ c)) =
      ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val := by
  refine Matrix.GeneralLinearGroup.ext fun x y => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective y
  change (permutedShape B σ).radicalMatrix F _ ((permutedShape B σ).index i a)
      ((permutedShape B σ).index j b) =
    ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val ((permutedShape B σ).index i a)
      ((permutedShape B σ).index j b)
  rw [inversionCoordinates_symm_entry]
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ((permutedShape B σ).radicalMatrix_apply_upper F _ hij a b).trans ?_
    by_cases hσ : σ⁻¹ j < σ⁻¹ i
    · have hr := (Unnormalized.isInversionRoot_index_iff B σ (i := i) (j := j) a b).mpr ⟨hij, hσ⟩
      rw [dite_eq_left hr]
      simp only [dite_eq_left hσ]
      rfl
    · have hr : ¬IsInversionRoot (B.blockPermutation σ⁻¹)
          ((permutedShape B σ).index i a, (permutedShape B σ).index j b) :=
        fun h => hσ ((Unnormalized.isInversionRoot_index_iff B σ (i := i) (j := j) a b).mp h).2
      rw [dite_eq_right hr,
        ite_eq_right ((permutedShape B σ).index_lt_index_of_block_lt hij a b).ne]
      exact dite_eq_right hσ
  · refine ((permutedShape B σ).radicalMatrix_apply_same F _ i a b).trans ?_
    rw [dite_eq_right fun h =>
      lt_irrefl i ((Unnormalized.isInversionRoot_index_iff B σ (i := i) (j := i) a b).mp h).1]
    simp only [(index_strictMono (permutedShape B σ) i).injective.eq_iff]
  · refine ((permutedShape B σ).radicalMatrix_apply_lower F _ hji a b).trans ?_
    rw [dite_eq_right fun h =>
        lt_asymm hji ((Unnormalized.isInversionRoot_index_iff B σ (i := i) (j := j) a b).mp h).1,
      ite_eq_right ((permutedShape B σ).index_lt_index_of_block_lt hji b a).ne']

variable [MeasurableSpace F] (μ : Measure F) [SigmaFinite μ]
  {E : Type*} [NormedAddCommGroup E]

omit [RCLike F] in
/-- Reading the inversion coordinates of `N_σ` as the inversion roots of
`τ = B.blockPermutation σ⁻¹` preserves the product measures. -/
theorem measurePreserving_inversionCoordinatesEquiv :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => F) (Unnormalized.inversionCoordinatesEquiv B σ))
      (Measure.pi fun _ : InversionCoordinates B σ => μ)
      (Measure.pi fun _ : InversionRoot (B.blockPermutation σ⁻¹) => μ) :=
  measurePreserving_piCongrLeft (fun _ : InversionRoot (B.blockPermutation σ⁻¹) => μ)
    (Unnormalized.inversionCoordinatesEquiv B σ)

theorem inversionRadical_piCongrLeft (x : InversionCoordinates B σ → F) :
    ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm
        (MeasurableEquiv.piCongrLeft (fun _ => F)
          (Unnormalized.inversionCoordinatesEquiv B σ) x)).val =
      inversionRadical F B σ x := by
  rw [← inversionRadical_eq_inversionCoordinates_symm]
  congr 1
  funext c
  exact Equiv.piCongrLeft_apply_apply (fun _ => F) _ x c

/-- Integrability over the inversion coordinates of `N_σ`, read on the inversion roots of `τ`. -/
theorem integrable_inversionRadical_iff (φ : Langlands.GeneralLinear N F → E) :
    Integrable (fun x => φ (inversionRadical F B σ x)) (Measure.pi fun _ => μ) ↔
      Integrable (fun X => φ ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val)
        (Measure.pi fun _ => μ) := by
  rw [← (measurePreserving_inversionCoordinatesEquiv B σ F μ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, inversionRadical_piCongrLeft]

/-- The integral over the inversion coordinates of `N_σ`, read on the inversion roots of `τ`. -/
theorem integral_inversionRadical [NormedSpace ℝ E] (φ : Langlands.GeneralLinear N F → E) :
    ∫ x, φ (inversionRadical F B σ x) ∂(Measure.pi fun _ => μ) =
      ∫ X, φ ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val
        ∂(Measure.pi fun _ => μ) := by
  rw [← (measurePreserving_inversionCoordinatesEquiv B σ F μ).integral_comp']
  simp only [inversionRadical_piCongrLeft]

/-- The intertwining integrands of `σ` and of its refinement have the same integrability. -/
theorem integrable_inversionRadical_singletonPermutation_iff
    (φ : Langlands.GeneralLinear N F → E) :
    Integrable (fun y => φ (inversionRadical F (singletons N) (singletonPermutation B σ) y))
        (Measure.pi fun _ => μ) ↔
      Integrable (fun x => φ (inversionRadical F B σ x)) (Measure.pi fun _ => μ) := by
  rw [integrable_inversionRadical_iff, integrable_inversionRadical_iff,
    singletons_blockPermutation_singletonPermutation]

/-- The intertwining integrals of `σ` and of its refinement agree. -/
theorem integral_inversionRadical_singletonPermutation [NormedSpace ℝ E]
    (φ : Langlands.GeneralLinear N F → E) :
    ∫ y, φ (inversionRadical F (singletons N) (singletonPermutation B σ) y)
        ∂(Measure.pi fun _ => μ) =
      ∫ x, φ (inversionRadical F B σ x) ∂(Measure.pi fun _ => μ) := by
  rw [integral_inversionRadical, integral_inversionRadical,
    singletons_blockPermutation_singletonPermutation]

/-! ### Block positions and parameters -/

/-- `τ⁻¹` carries position `a` of block `i` of `σB` to position `a` of block `σ⁻¹ i` of `B`,
in terms of the standard numberings. -/
theorem indexEquiv_symm_blockPermutation_inv (q : Fin N) :
    B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ q) =
      B.permuteIndexEquiv σ⁻¹ ((permutedShape B σ).indexEquiv.symm q) := by
  simp [blockPermutation, Equiv.Perm.inv_def]
  rfl

/-- `τ⁻¹` carries the block `i` of `σB` into the block `σ⁻¹ i` of `B`. -/
theorem coordinateBlock_blockPermutation_inv (q : Fin N) :
    B.coordinateBlock ((B.blockPermutation σ⁻¹)⁻¹ q) =
      σ⁻¹ ((permutedShape B σ).coordinateBlock q) := by
  unfold coordinateBlock
  rw [indexEquiv_symm_blockPermutation_inv]
  rfl

/-- `τ⁻¹` keeps the position of a coordinate inside its block. -/
theorem position_blockPermutation_inv (q : Fin N) :
    ((B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ q)).2 : ℕ) =
      ((permutedShape B σ).indexEquiv.symm q).2 := by
  rw [indexEquiv_symm_blockPermutation_inv]
  rfl

/-- The parameter of the singleton refinement: coordinate `p` gets the parameter of its block. -/
def singletonParameter (s : Fin B.length → ℂ) : Fin (singletons N).length → ℂ :=
  fun p => s (B.coordinateBlock p)

/-- Refining and permuting parameters commute. -/
theorem permutedParameter_singletonParameter (s : Fin B.length → ℂ) :
    permutedParameter (singletonPermutation B σ) (singletonParameter B s) =
      singletonParameter (permutedShape B σ) (permutedParameter σ s) := by
  funext q
  change s (B.coordinateBlock ((B.blockPermutation σ⁻¹)⁻¹ q)) =
    s (σ⁻¹ ((permutedShape B σ).coordinateBlock q))
  rw [coordinateBlock_blockPermutation_inv]

/-! ### Inversions -/

/-- An inversion of the refined permutation lies over an inversion of `σ`. -/
theorem mem_permutationInversions_of_singletonPermutation {pq : Fin N × Fin N}
    (h : pq ∈ permutationInversions (singletons N).length (singletonPermutation B σ)) :
    (B.coordinateBlock pq.1, B.coordinateBlock pq.2) ∈ permutationInversions B.length σ := by
  obtain ⟨p, q⟩ := pq
  rw [mem_permutationInversions_iff] at h ⊢
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective q
  obtain ⟨k, rfl⟩ := σ⁻¹.surjective k
  obtain ⟨l, rfl⟩ := σ⁻¹.surjective l
  change B.index (σ⁻¹ k) a < B.index (σ⁻¹ l) b ∧ B.blockPermutation σ⁻¹ (B.index (σ⁻¹ l) b) <
    B.blockPermutation σ⁻¹ (B.index (σ⁻¹ k) a) at h
  rw [blockPermutation_index, blockPermutation_index] at h
  change blockIndex B (B.index (σ⁻¹ k) a) < blockIndex B (B.index (σ⁻¹ l) b) ∧
    σ (blockIndex B (B.index (σ⁻¹ l) b)) < σ (blockIndex B (B.index (σ⁻¹ k) a))
  rw [blockIndex_index, blockIndex_index, show σ (σ⁻¹ l) = l from σ.apply_symm_apply l,
    show σ (σ⁻¹ k) = k from σ.apply_symm_apply k]
  obtain ⟨h1, h2⟩ := h
  have hkl : σ⁻¹ k ≤ σ⁻¹ l := Unnormalized.le_of_index_lt B a b h1
  have hlk : l ≤ k := Unnormalized.le_of_index_lt (permutedShape B σ) b a h2
  rcases hlk.lt_or_eq with hlk | rfl
  · exact ⟨hkl.lt_of_ne fun he => hlk.ne (σ⁻¹.injective he).symm, hlk⟩
  · exact (lt_asymm ((index_strictMono B _).lt_iff_lt.mp h1)
      ((index_strictMono (permutedShape B σ) _).lt_iff_lt.mp h2)).elim

/-- The cone of `σ` refines into the cone of its refinement. -/
theorem singletonParameter_cone {c : ℝ} {s : Fin B.length → ℂ}
    (hs : ∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) :
    ∀ pq ∈ permutationInversions (singletons N).length (singletonPermutation B σ),
      c < (singletonParameter B s pq.1 - singletonParameter B s pq.2).re :=
  fun _ h => hs _ (mem_permutationInversions_of_singletonPermutation B σ h)

end Langlands.NormalizedIntertwining.Archimedean
