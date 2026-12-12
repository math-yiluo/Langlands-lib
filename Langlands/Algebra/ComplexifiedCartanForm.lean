import Langlands.Algebra.ComplexifiedCartan
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open Module
open scoped TensorProduct

namespace LieSubalgebra

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Scalar extension of a real Lie subalgebra, identified with its embedded
    complexification. -/
def complexificationEquiv (C : LieSubalgebra ℝ L) : (ℂ ⊗[ℝ] C) ≃ₗ[ℂ] C.complexification := by
  let f := Langlands.Algebra.LieCentralRadical.baseChangeHom (K := ℂ) C.incl
  let j := f.toLinearMap.codRestrict C.complexification.toSubmodule
    (fun x => (LieHom.mem_range _ _).mpr ⟨x, rfl⟩)
  have hinj : Function.Injective f := by
    change Function.Injective (C.incl.toLinearMap.lTensor ℂ)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  refine LinearEquiv.ofBijective j ⟨fun x y h => hinj (congrArg Subtype.val h), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := (LieHom.mem_range f _).mp y.2
  exact ⟨x, Subtype.ext hx⟩

@[simp]
theorem complexificationEquiv_one_tmul (C : LieSubalgebra ℝ L) (x : C) :
    C.complexificationEquiv ((1 : ℂ) ⊗ₜ[ℝ] x) = C.complexificationOfReal x := rfl

/-- The complexification basis obtained by scalar extension from a real basis. -/
def complexificationBasis (C : LieSubalgebra ℝ L) (b : Basis ι ℝ C) :
    Basis ι ℂ C.complexification :=
  (Algebra.TensorProduct.basis ℂ b).map C.complexificationEquiv

@[simp]
theorem complexificationBasis_apply (C : LieSubalgebra ℝ L) (b : Basis ι ℝ C) (i : ι) :
    C.complexificationBasis b i = C.complexificationOfReal (b i) := by
  rw [complexificationBasis, Basis.map_apply, Algebra.TensorProduct.basis_apply,
    complexificationEquiv_one_tmul]

theorem finrank_complexification (C : LieSubalgebra ℝ L) [FiniteDimensional ℝ C] :
    finrank ℂ C.complexification = finrank ℝ C := by
  rw [finrank_eq_card_basis (C.complexificationBasis (finBasis ℝ C)), Fintype.card_fin]

@[simp]
theorem baseChange_bilinForm_complexificationOfReal (C : LieSubalgebra ℝ L)
    (B : LinearMap.BilinForm ℝ L) (x y : C) :
    ((B.baseChange ℂ).restrict C.complexification.toSubmodule)
        (C.complexificationOfReal x) (C.complexificationOfReal y) =
      ((B.restrict C.toSubmodule) x y : ℂ) := by
  change B.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] (x : L)) ((1 : ℂ) ⊗ₜ[ℝ] (y : L)) = _
  rw [LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
  rfl

/-- A nondegenerate form on the real subalgebra remains nondegenerate on its
    embedded complexification. -/
theorem nondegenerate_baseChange_bilinForm_restrict (C : LieSubalgebra ℝ L)
    [FiniteDimensional ℝ C] (B : LinearMap.BilinForm ℝ L)
    (hB : (B.restrict C.toSubmodule).Nondegenerate) :
    ((B.baseChange ℂ).restrict C.complexification.toSubmodule).Nondegenerate := by
  let b := finBasis ℝ C
  let c := C.complexificationBasis b
  have hm : LinearMap.BilinForm.toMatrix c ((B.baseChange ℂ).restrict C.complexification.toSubmodule) =
      (LinearMap.BilinForm.toMatrix b (B.restrict C.toSubmodule)).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply, c, complexificationBasis_apply]
    exact C.baseChange_bilinForm_complexificationOfReal B (b i) (b j)
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero c, hm, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  exact (algebraMap ℝ ℂ).injective.ne ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)

end LieSubalgebra
