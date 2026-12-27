import Langlands.Endoscopy.Real.ProductRealRotationWeil
import Langlands.Endoscopy.Real.ProductRealPairMove

/-! # Orthogonal coordinates on the isotropic axes in chamber order -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open EvenOrthogonal (Space full dual pairing)
open TorusCocycle

variable {s : Shape} {m : ℕ} (hn : s.NO = 2 * (m + 1))

/-- The standard space of the dual group in the split coordinates of `axisForm`. -/
def axes (hn : s.NO = 2 * (m + 1)) : Space m ℂ ≃ₗ[ℂ] (Index s × Bool → ℂ) :=
  (pairCoordinates hn).trans (axisPairs (Index s)).symm

theorem axisPairs_axes (v : Space m ℂ) : axisPairs (Index s) (axes hn v) = pairCoordinates hn v :=
  (axisPairs (Index s)).apply_symm_apply _

theorem axes_pairing (v w : Space m ℂ) :
    (axisForm (Index s)).toBilin' (axes hn v) (axes hn w) = pairing m (1 : ℂˣ) v w := by
  rw [Matrix.toBilin'_apply', dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, axisForm_mulVec, oppositeAxis]
  change ∑ i, ((pairCoordinates hn v i).2 * (pairCoordinates hn w i).1 +
    (pairCoordinates hn v i).1 * (pairCoordinates hn w i).2) = _
  rw [← Equiv.sum_comp (chamberOrder hn)]
  simp only [pairCoordinates_apply]
  simp_rw [add_comm ((torusPairs m v _).2 * _) _]
  rw [Fintype.sum_option]
  simp only [pairing, torusPairs, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Units.val_one]
  ring

/-- The matrix of a full orthogonal transformation in the chamber coordinates. -/
def fullMatrix (hn : s.NO = 2 * (m + 1)) : full m (1 : ℂˣ) →* PlaneMatrix (Index s) where
  toFun g := LinearMap.toMatrix' ((axes hn).toLinearMap ∘ₗ g.val.toLinearMap ∘ₗ
    (axes hn).symm.toLinearMap)
  map_one' := by
    apply Matrix.mulVec_injective
    funext x
    rw [LinearMap.toMatrix'_mulVec, one_mulVec]
    exact (axes hn).apply_symm_apply x
  map_mul' g h := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    change axes hn (g.val (h.val ((axes hn).symm x))) =
      axes hn (g.val ((axes hn).symm (axes hn (h.val ((axes hn).symm x)))))
    rw [LinearEquiv.symm_apply_apply]

theorem fullMatrix_apply (g : full m (1 : ℂˣ)) (v : Space m ℂ) :
    fullMatrix hn g *ᵥ axes hn v = axes hn (g.val v) := by
  change LinearMap.toMatrix' _ *ᵥ _ = _
  rw [LinearMap.toMatrix'_mulVec]
  change axes hn (g.val ((axes hn).symm (axes hn v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem fullMatrix_injective : Function.Injective (fullMatrix hn) := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply (axes hn).injective
  rw [← fullMatrix_apply, ← fullMatrix_apply, he]

theorem det_fullMatrix (g : full m (1 : ℂˣ)) :
    (fullMatrix hn g).det = (EvenOrthogonal.det m (1 : ℂˣ) g : ℂ) := by
  change (LinearMap.toMatrix' _).det = (LinearEquiv.det g.val).val
  rw [LinearMap.det_toMatrix', LinearEquiv.coe_det, LinearMap.det_conj]

private theorem preserves_axes (A : PlaneMatrix (Index s)) :
    A ∈ matrixIsometries (axisForm (Index s)) ↔
      ∀ v w : Space m ℂ, (axisForm (Index s)).toBilin' (A *ᵥ axes hn v) (A *ᵥ axes hn w) =
        pairing m (1 : ℂˣ) v w := by
  have he : A ∈ matrixIsometries (axisForm (Index s)) ↔
      (axisForm (Index s)).toBilin'.comp A.toLin' A.toLin' = (axisForm (Index s)).toBilin' := by
    rw [Matrix.toBilin'_comp, Matrix.toBilin'.injective.eq_iff]
    rfl
  rw [he]
  simp only [← axes_pairing hn]
  constructor
  · intro h v w
    exact congrArg (fun B : LinearMap.BilinForm ℂ (Index s × Bool → ℂ) =>
      B (axes hn v) (axes hn w)) h
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (axes hn).surjective x
    obtain ⟨w,rfl⟩ := (axes hn).surjective y
    exact h v w

theorem fullMatrix_isometry (g : full m (1 : ℂˣ)) :
    fullMatrix hn g ∈ matrixIsometries (axisForm (Index s)) := by
  rw [preserves_axes hn]
  intro v w
  rw [fullMatrix_apply, fullMatrix_apply, axes_pairing]
  exact g.property v w

theorem range_fullMatrix : Set.range (fullMatrix hn) = matrixIsometries (axisForm (Index s)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    exact fullMatrix_isometry hn g
  intro A ha
  have hd : (axisForm (Index s)).det ≠ 0 := by rw [det_axisForm]; exact pow_ne_zero _ (by simp)
  have hnz : A.det ≠ 0 := by
    intro hz
    have h : (Aᵀ * axisForm (Index s) * A).det = (axisForm (Index s)).det := congrArg Matrix.det ha
    simp [det_mul, hz, hd.symm] at h
  have hi : Function.Injective A.toLin' := Matrix.mulVec_injective_of_det_ne_zero hnz
  let L := LinearEquiv.ofBijective A.toLin' ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let g := ((axes hn).trans L).trans (axes hn).symm
  have hg (v : Space m ℂ) : axes hn (g v) = A *ᵥ axes hn v :=
    (axes hn).apply_symm_apply (L (axes hn v))
  have his : g ∈ full m (1 : ℂˣ) := by
    intro v w
    change pairing m (1 : ℂˣ) (g v) (g w) = pairing m (1 : ℂˣ) v w
    rw [← axes_pairing hn, hg, hg]
    exact (preserves_axes hn A).mp ha v w
  refine ⟨⟨g,his⟩,Matrix.mulVec_injective ?_⟩
  funext x
  obtain ⟨v,rfl⟩ := (axes hn).surjective x
  rw [fullMatrix_apply]
  exact hg v

/-- The same coordinates restricted to the connected dual group. -/
def dualMatrix (hn : s.NO = 2 * (m + 1)) : dual m →* PlaneMatrix (Index s) :=
  (fullMatrix hn).comp (dual m).subtype

theorem range_dualMatrix : Set.range (dualMatrix hn) = properMatrices (axisForm (Index s)) := by
  ext A
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨fullMatrix_isometry hn g.val, ?_⟩
    change (fullMatrix hn g.val).det = 1
    rw [det_fullMatrix, show EvenOrthogonal.det m (1 : ℂˣ) g.val = 1 from g.property]
    rfl
  · rintro ⟨h,hd⟩
    obtain ⟨g,rfl⟩ := (range_fullMatrix hn ▸ h : A ∈ Set.range (fullMatrix hn))
    rw [det_fullMatrix] at hd
    exact ⟨⟨g,Units.ext hd⟩,rfl⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
