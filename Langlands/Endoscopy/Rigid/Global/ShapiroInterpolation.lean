import Mathlib.RingTheory.Discriminant
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Interpolation of equivariant functions on a finite Galois group

The coefficient calculation behind the induced-module interpretation of
geometric local adeles in Kaletha, *Global rigid inner forms*, §3.5.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.ShapiroInterpolation

open Module

variable {F E L : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] [Field L] [Algebra F L] [IsAlgClosed L]

/-- All embeddings into `L` are obtained from the chosen one by conjugation. -/
def embeddings (j : E →ₐ[F] L) : Gal(E/F) ≃ (E →ₐ[F] L) := by
  let f : Gal(E/F) → (E →ₐ[F] L) := fun σ => j.comp σ.toAlgHom
  have hi : Function.Injective f := fun σ τ h =>
    AlgEquiv.ext fun x => j.injective (DFunLike.congr_fun h x)
  refine Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi, ?_⟩)
  refine le_antisymm (Nat.card_le_card_of_injective f hi) ?_
  rw [IsGalois.card_aut_eq_finrank]
  exact card_algHom_le_finrank F E L

variable [Fintype Gal(E/F)] (j : E →ₐ[F] L) (b : Basis Gal(E/F) F E)

/-- Evaluate coefficients against all conjugates of a basis. -/
def expand (c : Gal(E/F) → L) (σ : Gal(E/F)) : L := ∑ i, c i * j (σ (b i))

theorem expand_bijective : Function.Bijective (expand j b) := by
  classical
  let M := Algebra.embeddingsMatrixReindex F L b (embeddings j)
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h
    have e : algebraMap F L (Algebra.discr F b) = M.det ^ 2 :=
      Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F L b (embeddings j)
    rw [h, zero_pow (by decide : 2 ≠ 0)] at e
    exact Algebra.discr_not_zero_of_basis F b ((map_eq_zero_iff _ (algebraMap F L).injective).mp e)
  have hm : expand j b = M.vecMul := rfl
  rw [hm]
  exact ⟨Matrix.vecMul_injective_iff_isUnit.mpr hM, Matrix.vecMul_surjective_iff_isUnit.mpr hM⟩

/-- The unique coefficient vector producing a given function. -/
def coefficients (f : Gal(E/F) → L) : Gal(E/F) → L :=
  (Equiv.ofBijective _ (expand_bijective j b)).symm f

theorem expand_coefficients (f : Gal(E/F) → L) : expand j b (coefficients j b f) = f :=
  (Equiv.ofBijective _ (expand_bijective j b)).apply_symm_apply f

variable {K : Type*} [Field K] [Algebra K L]
  (δ : Gal(L/K) → Gal(E/F)) (hδ : ∀ d x, j (δ d x) = d (j x))
  (f : Gal(E/F) → L) (hf : ∀ d σ, f (δ d * σ) = d (f σ))

include hδ hf in
theorem fixed_coefficients (d : Gal(L/K)) (i : Gal(E/F)) :
    d (coefficients j b f i) = coefficients j b f i := by
  suffices e : (fun k => d (coefficients j b f k)) = coefficients j b f from congrFun e i
  apply (expand_bijective j b).injective
  funext τ
  obtain ⟨σ, rfl⟩ := (Equiv.mulLeft (δ d)).surjective τ
  change expand j b _ (δ d * σ) = expand j b _ (δ d * σ)
  rw [expand_coefficients, hf]
  have e := congrFun (expand_coefficients j b f) σ
  rw [← e]
  simp only [expand, AlgEquiv.mul_apply, hδ, map_sum, map_mul]

variable [IsGalois K L]

include hδ hf in
/-- Equivariant functions have a unique expansion with coefficients in the base field `K`. -/
theorem existsUnique_expansion : ∃! a : Gal(E/F) → K,
    ∀ σ, (∑ i, algebraMap K L (a i) * j (σ (b i))) = f σ := by
  have hc (i) : coefficients j b f i ∈ Set.range (algebraMap K L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun d =>
      fixed_coefficients j b δ hδ f hf d i
  choose a ha using hc
  refine ⟨a, fun σ => ?_, fun a' h => ?_⟩
  · simp only [ha]
    exact congrFun (expand_coefficients j b f) σ
  · have e : (fun i => algebraMap K L (a' i)) = coefficients j b f := by
      apply (expand_bijective j b).injective
      rw [expand_coefficients]
      exact funext h
    exact funext fun i => (algebraMap K L).injective ((congrFun e i).trans (ha i).symm)

end Langlands.Endoscopy.Rigid.Global.ShapiroInterpolation
