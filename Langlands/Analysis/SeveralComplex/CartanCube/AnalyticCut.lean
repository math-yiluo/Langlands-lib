import Langlands.Analysis.SeveralComplex.CartanCube.Splitting
import Langlands.Analysis.SeveralComplex.CartanCube.Runge

/-! # Cousin and splitting properties of cuts of cubes, without bounds

This file packages the quantitative results on a real cut of a cube (`exists_cousin_split`,
`exists_mul_split`, `exists_approx_slice`) as statements about arbitrary open neighbourhoods,
which is the form used in the sheaf-theoretic gluing of Cartan's theory of cubes.

* `CousinPair X' X''`: every map with values in a complete complex normed space that is
  holomorphic near `X' ∩ X''` is the difference of maps holomorphic near `X'` and near `X''` (on a
  common open set inside the given neighbourhood).
* `SplitPair X' X''`: for holomorphic maps `A`, `B` near `X' ∩ X''` with values in a complex
  Banach algebra with `‖1‖ = 1`, there are `B'` holomorphic near `X''` and invertible holomorphic `E'` near `X'`,
  `E''` near `X''` with `1 + A (B' - B) = E' E''` near `X' ∩ X''`. This is the combination of
  the Runge approximation `B' ≈ B` and Cartan's splitting of the near-identity map
  `1 + A (B' - B)` used to glue generators (H. Cartan, *Séminaire* 1951/52, exposé 19).

Both properties hold for the two halves of a real cut of a cube (`cousinPair_cut`,
`splitPair_cut`), are invariant under continuous linear automorphisms (`CousinPair.image`,
`SplitPair.image`), and therefore also hold for imaginary cuts (`cousinPair_cutIm`,
`splitPair_cutIm`), which are images of real cuts of the rotated cube under the rotation
`rotI j : z ↦ (z with z_j replaced by i z_j)`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Set Metric Complex

section Props

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The additive Cousin property of a pair of sets: every map with values in a complete complex
normed space that is holomorphic near `X' ∩ X''` is, near `X' ∩ X''`, a difference of maps
holomorphic near `X'` and near `X''`. -/
def CousinPair (X' X'' : Set E) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (W : Set E),
    IsOpen W → X' ∩ X'' ⊆ W → ∀ f : E → V, DifferentiableOn ℂ f W →
    ∃ U' U'' : Set E, IsOpen U' ∧ IsOpen U'' ∧ X' ⊆ U' ∧ X'' ⊆ U'' ∧ U' ∩ U'' ⊆ W ∧
      ∃ f' f'' : E → V, DifferentiableOn ℂ f' U' ∧ DifferentiableOn ℂ f'' U'' ∧
        ∀ z ∈ U' ∩ U'', f z = f' z - f'' z

/-- The splitting property of a pair of sets: for holomorphic maps `A`, `B` near `X' ∩ X''` with
values in a complex Banach algebra with `‖1‖ = 1` there are `B'` holomorphic near `X''` and invertible
holomorphic `E'` near `X'` and `E''` near `X''` with `1 + A (B' - B) = E' E''` near
`X' ∩ X''`. -/
def SplitPair (X' X'' : Set E) : Prop :=
  ∀ (𝔄 : Type) [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [NormOneClass 𝔄] [CompleteSpace 𝔄]
    (W : Set E), IsOpen W → X' ∩ X'' ⊆ W → ∀ A B : E → 𝔄, DifferentiableOn ℂ A W →
    DifferentiableOn ℂ B W →
    ∃ U' U'' : Set E, IsOpen U' ∧ IsOpen U'' ∧ X' ⊆ U' ∧ X'' ⊆ U'' ∧ U' ∩ U'' ⊆ W ∧
      ∃ B' E' E'' : E → 𝔄, DifferentiableOn ℂ B' U'' ∧ DifferentiableOn ℂ E' U' ∧
        DifferentiableOn ℂ E'' U'' ∧ (∀ z ∈ U', IsUnit (E' z)) ∧ (∀ z ∈ U'', IsUnit (E'' z)) ∧
        ∀ z ∈ U' ∩ U'', 1 + A z * (B' z - B z) = E' z * E'' z

theorem CousinPair.image {X' X'' : Set E} (h : CousinPair X' X'') (L : E ≃L[ℂ] F) :
    CousinPair (L '' X') (L '' X'') := by
  intro V _ _ _ W hW hS f hf
  have hW' : IsOpen (L ⁻¹' W) := hW.preimage L.continuous
  have hS' : X' ∩ X'' ⊆ L ⁻¹' W := fun z hz => hS ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩
  have hf' : DifferentiableOn ℂ (f ∘ L) (L ⁻¹' W) :=
    hf.comp L.differentiableOn (mapsTo_preimage _ _)
  obtain ⟨U', U'', hU', hU'', hX', hX'', hUW, f', f'', hf', hf'', heq⟩ := h V _ hW' hS' _ hf'
  refine ⟨L '' U', L '' U'', L.isOpenMap _ hU', L.isOpenMap _ hU'', image_mono hX',
    image_mono hX'', ?_, f' ∘ L.symm, f'' ∘ L.symm, ?_, ?_, ?_⟩
  · rw [← image_inter L.injective]
    exact image_subset_iff.2 hUW
  · rw [L.image_eq_preimage_symm]
    exact hf'.comp L.symm.differentiableOn (mapsTo_preimage _ _)
  · rw [L.image_eq_preimage_symm]
    exact hf''.comp L.symm.differentiableOn (mapsTo_preimage _ _)
  · rw [← image_inter L.injective]
    rintro _ ⟨z, hz, rfl⟩
    simpa using heq z hz

theorem SplitPair.image {X' X'' : Set E} (h : SplitPair X' X'') (L : E ≃L[ℂ] F) :
    SplitPair (L '' X') (L '' X'') := by
  intro 𝔄 _ _ _ _ W hW hS A B hA hB
  have hW' : IsOpen (L ⁻¹' W) := hW.preimage L.continuous
  have hS' : X' ∩ X'' ⊆ L ⁻¹' W := fun z hz => hS ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩
  obtain ⟨U', U'', hU', hU'', hX', hX'', hUW, B', E', E'', hB', hE', hE'', hu', hu'', heq⟩ :=
    h 𝔄 _ hW' hS' (A ∘ L) (B ∘ L) (hA.comp L.differentiableOn (mapsTo_preimage _ _))
      (hB.comp L.differentiableOn (mapsTo_preimage _ _))
  refine ⟨L '' U', L '' U'', L.isOpenMap _ hU', L.isOpenMap _ hU'', image_mono hX',
    image_mono hX'', ?_, B' ∘ L.symm, E' ∘ L.symm, E'' ∘ L.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_inter L.injective]
    exact image_subset_iff.2 hUW
  · rw [L.image_eq_preimage_symm]
    exact hB'.comp L.symm.differentiableOn (mapsTo_preimage _ _)
  · rw [L.image_eq_preimage_symm]
    exact hE'.comp L.symm.differentiableOn (mapsTo_preimage _ _)
  · rw [L.image_eq_preimage_symm]
    exact hE''.comp L.symm.differentiableOn (mapsTo_preimage _ _)
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hu' z hz
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hu'' z hz
  · rw [← image_inter L.injective]
    rintro _ ⟨z, hz, rfl⟩
    simpa using heq z hz

end Props

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The two halves of a real cut of a cube have the additive Cousin property. -/
theorem cousinPair_cut (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).re)
    (ht' : (Q.lo j).re ≤ t) :
    CousinPair (Q.cutLeft j t ht ht').toSet (Q.cutRight j t ht ht').toSet := by
  intro V _ _ _ W hW hS f hf
  rw [Cube.toSet_cutLeft_inter_toSet_cutRight ht ht'] at hS
  set S := Q.slice j t
  obtain ⟨δ, hδ, hδW⟩ := S.exists_thick_subset hW hS
  obtain ⟨M, hM⟩ := (S.isCompact_cthick (δ / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono ((S.cthick_subset_thick (half_lt_self hδ)).trans hδW))
  obtain ⟨f', f'', hf', hf'', heq, -, -⟩ := exists_cousin_split Q j ht ht' (δ := δ / 2)
    (η := δ / 4) (by positivity) (by linarith)
    (hf.mono ((S.thick_mono (by linarith)).trans hδW))
    (fun z hz => hM z (S.thick_subset_cthick _ hz))
  have hdiff : δ / 2 - δ / 4 = δ / 4 := by ring
  rw [hdiff] at hf' hf'' heq
  refine ⟨_, _, Cube.isOpen_thick _ _, Cube.isOpen_thick _ _,
    (Q.cutLeft j t ht ht').toSet_subset_thick (by positivity),
    (Q.cutRight j t ht ht').toSet_subset_thick (by positivity), ?_, f', f'', hf', hf'', ?_⟩
  · rw [Cube.thick_cutLeft_inter_thick_cutRight ht ht']
    exact (S.thick_mono (by linarith)).trans hδW
  · intro z hz
    rw [Cube.thick_cutLeft_inter_thick_cutRight ht ht'] at hz
    exact heq z hz

/-- The two halves of a real cut of a cube have the splitting property. -/
theorem splitPair_cut (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).re)
    (ht' : (Q.lo j).re ≤ t) :
    SplitPair (Q.cutLeft j t ht ht').toSet (Q.cutRight j t ht ht').toSet := by
  intro 𝔄 _ _ _ _ W hW hS A B hA hB
  rw [Cube.toSet_cutLeft_inter_toSet_cutRight ht ht'] at hS
  set S := Q.slice j t
  obtain ⟨δ₀, hδ₀, hδW⟩ := S.exists_thick_subset hW hS
  set δ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hthickW : S.thick (2 * δ) ⊆ W := by
    rw [show 2 * δ = δ₀ by rw [hδdef]; ring]; exact hδW
  obtain ⟨MA, hMA⟩ := (S.isCompact_cthick δ).exists_bound_of_continuousOn
    (hA.continuousOn.mono ((S.cthick_subset_thick (by linarith)).trans hthickW))
  have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA _ (S.toSet_subset_cthick hδ.le S.lo_mem))
  obtain ⟨ε, hε, hsplit⟩ := exists_mul_split (𝔄 := 𝔄) Q j ht ht' hδ
  obtain ⟨B', hB', hBB'⟩ := exists_approx_slice Q j t hδ (hB.mono hthickW)
    (ε := ε / (MA + 1)) (by positivity)
  have hSQ : S.thick δ ⊆ Q.thick (2 * δ) :=
    (Cube.thick_slice_subset ht ht' δ).trans (Q.thick_mono (by linarith))
  have h1 : S.thick δ ⊆ W := (S.thick_mono (by linarith)).trans hthickW
  have hg : DifferentiableOn ℂ (fun z => 1 + A z * (B' z - B z)) (S.thick δ) :=
    (differentiableOn_const 1).add ((hA.mono h1).mul ((hB'.mono hSQ).sub (hB.mono h1)))
  have hgε : ∀ z ∈ S.thick δ, ‖(1 + A z * (B' z - B z)) - 1‖ ≤ ε := by
    intro z hz
    have hz' := S.thick_subset_cthick δ hz
    rw [add_sub_cancel_left]
    calc ‖A z * (B' z - B z)‖ ≤ ‖A z‖ * ‖B' z - B z‖ := norm_mul_le _ _
      _ ≤ MA * (ε / (MA + 1)) := by
          refine mul_le_mul (hMA z hz') ?_ (norm_nonneg _) hMA0
          rw [norm_sub_rev]; exact hBB' z hz'
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  obtain ⟨g', g'', hg', hg'', hu', hu'', hgg⟩ := hsplit _ hg hgε
  refine ⟨_, _, Cube.isOpen_thick _ _, Cube.isOpen_thick _ _,
    (Q.cutLeft j t ht ht').toSet_subset_thick (half_pos hδ),
    (Q.cutRight j t ht ht').toSet_subset_thick (half_pos hδ), ?_, B', g', g'',
    hB'.mono ?_, hg', hg'', hu', hu'', ?_⟩
  · rw [Cube.thick_cutLeft_inter_thick_cutRight ht ht']
    exact (S.thick_mono (by linarith)).trans hthickW
  · exact (Cube.thick_cutRight_subset _).trans (Q.thick_mono (by linarith))
  · intro z hz
    rw [Cube.thick_cutLeft_inter_thick_cutRight ht ht'] at hz
    exact hgg z hz

/-! ### Imaginary cuts -/

/-- Multiplication of the `j`-th coordinate by `i`, as a linear automorphism. -/
def rotILin (j : σ) : (σ → ℂ) ≃ₗ[ℂ] (σ → ℂ) where
  toFun z := Function.update z j (I * z j)
  invFun z := Function.update z j (-I * z j)
  map_add' z w := by
    ext k; by_cases hk : k = j
    · subst hk; simp [mul_add]
    · simp [Function.update_of_ne hk]
  map_smul' c z := by
    ext k; by_cases hk : k = j
    · subst hk; simp; ring
    · simp [Function.update_of_ne hk]
  left_inv z := by
    ext k; by_cases hk : k = j
    · subst hk; simp only [Function.update_self]
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    · simp [Function.update_of_ne hk]
  right_inv z := by
    ext k; by_cases hk : k = j
    · subst hk; simp only [Function.update_self]
      rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    · simp [Function.update_of_ne hk]

/-- Multiplication of the `j`-th coordinate by `i`, as a continuous linear automorphism. -/
def rotI (j : σ) : (σ → ℂ) ≃L[ℂ] (σ → ℂ) := (rotILin j).toContinuousLinearEquiv

theorem rotI_apply (j : σ) (z : σ → ℂ) : rotI j z = Function.update z j (I * z j) := rfl

theorem rotI_symm_apply (j : σ) (z : σ → ℂ) :
    (rotI j).symm z = Function.update z j (-I * z j) := rfl

theorem image_rotI_cutLeft (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).im)
    (ht' : (Q.lo j).im ≤ t) :
    rotI j '' ((Q.rot j).cutLeft j t (by simpa [Cube.rot] using ht)
      (by simpa [Cube.rot] using ht')).toSet = (Q.cutLow j t ht ht').toSet := by
  ext z
  rw [(rotI j).image_eq_preimage_symm, mem_preimage, Cube.mem_toSet_cutLeft, Cube.mem_toSet_rot,
    Cube.mem_toSet_cutLow, rotI_symm_apply]
  simp only [Function.update_self, Function.update_idem]
  have h1 : I * (-I * z j) = z j := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have h2 : (-I * z j).re = (z j).im := by simp
  rw [h1, h2, Function.update_eq_self]

theorem image_rotI_cutRight (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).im)
    (ht' : (Q.lo j).im ≤ t) :
    rotI j '' ((Q.rot j).cutRight j t (by simpa [Cube.rot] using ht)
      (by simpa [Cube.rot] using ht')).toSet = (Q.cutHigh j t ht ht').toSet := by
  ext z
  rw [(rotI j).image_eq_preimage_symm, mem_preimage, Cube.mem_toSet_cutRight, Cube.mem_toSet_rot,
    Cube.mem_toSet_cutHigh, rotI_symm_apply]
  simp only [Function.update_self, Function.update_idem]
  have h1 : I * (-I * z j) = z j := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have h2 : (-I * z j).re = (z j).im := by simp
  rw [h1, h2, Function.update_eq_self]

/-- The two halves of an imaginary cut of a cube have the additive Cousin property. -/
theorem cousinPair_cutIm (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).im)
    (ht' : (Q.lo j).im ≤ t) :
    CousinPair (Q.cutLow j t ht ht').toSet (Q.cutHigh j t ht ht').toSet := by
  rw [← image_rotI_cutLeft Q j ht ht', ← image_rotI_cutRight Q j ht ht']
  exact (cousinPair_cut _ j _ _).image (rotI j)

/-- The two halves of an imaginary cut of a cube have the splitting property. -/
theorem splitPair_cutIm (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).im)
    (ht' : (Q.lo j).im ≤ t) :
    SplitPair (Q.cutLow j t ht ht').toSet (Q.cutHigh j t ht ht').toSet := by
  rw [← image_rotI_cutLeft Q j ht ht', ← image_rotI_cutRight Q j ht ht']
  exact (splitPair_cut _ j _ _).image (rotI j)

end Langlands.Analysis.SeveralComplex.CartanCube
