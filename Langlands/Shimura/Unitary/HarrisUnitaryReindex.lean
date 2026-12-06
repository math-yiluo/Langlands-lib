import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Langlands.Shimura.Unitary.HarrisRankOneGeneration

/-! # Reindexing the Harris unitary matrix chart -/

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ≃ J) (d : I)

private def familyReindex (R : Type*) [CommSemiring R]
    (B : Type*) [Semiring B] [Algebra R B] : (I → B) ≃ₐ[R] (J → B) where
  toEquiv := Equiv.arrowCongr e (Equiv.refl B)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Reindex the matrices by the real-place equivalence `e`. -/
def harrisMatrixReindex (n : ℕ) :
    (I → Matrix (Fin n) (Fin n) ℂ) ≃ₐ[ℝ] (J → Matrix (Fin n) (Fin n) ℂ) :=
  familyReindex e ℝ (Matrix (Fin n) (Fin n) ℂ)

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "reindex" => harrisMatrixReindex e n
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "τ" => harrisArchimedeanInvolution n J (e d)

theorem harrisMatrixReindex_involution (X : I → Mat) :
    reindex (σ X) = τ (reindex X) := by
  funext j
  change signatureAdjoint n (if e.symm j = d then n - 1 else n) (X (e.symm j)) =
    signatureAdjoint n (if j = e d then n - 1 else n) (X (e.symm j))
  simp only [Equiv.symm_apply_eq]

/-- The unitary chart reindexing is a multiplicative homeomorphism. -/
def harrisUnitaryReindex :
    HarrisUnitaryGroup n I d ≃ₜ* HarrisUnitaryGroup n J (e d) := by
  let u := AlgebraInvolution.unitaryEquiv σ τ reindex (harrisMatrixReindex_involution e d)
  have hf : Continuous (reindex : (I → Mat) → J → Mat) :=
    continuous_pi fun j => continuous_apply (e.symm j)
  have hb : Continuous ((reindex).symm : (J → Mat) → I → Mat) :=
    continuous_pi fun i => continuous_apply (e i)
  refine ⟨u, continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_⟩
  · exact (hf.units_map (reindex).toMonoidHom).comp continuous_subtype_val
  · exact (hb.units_map (reindex).symm.toMonoidHom).comp continuous_subtype_val

theorem harrisUnitaryReindex_val (g : HarrisUnitaryGroup n I d) :
    (((harrisUnitaryReindex e d g).val : (J → Mat)ˣ) : J → Mat) = reindex (g.val : I → Mat) :=
  rfl

theorem harrisUnitaryReindex_symm_val (g : HarrisUnitaryGroup n J (e d)) :
    ((((harrisUnitaryReindex e d).symm g).val : (I → Mat)ˣ) : I → Mat) =
      (reindex).symm (g.val : J → Mat) :=
  rfl

theorem harrisUnitaryReindex_mem_compact (g : HarrisUnitaryGroup n I d) :
    harrisUnitaryReindex e d g ∈ harrisUnitaryCompact n J (e d) ↔
      g ∈ harrisUnitaryCompact n I d := by
  rw [mem_harrisUnitaryCompact_iff, mem_harrisUnitaryCompact_iff]
  change (∀ j : J, g.val.val (e.symm j) * star (g.val.val (e.symm j)) = 1) ↔ _
  exact ⟨fun h i => by simpa only [e.symm_apply_apply] using h (e i), fun h j => h (e.symm j)⟩

/-- The unitary chart reindexing restricts to the compact subgroups. -/
def harrisUnitaryCompactReindex :
    harrisUnitaryCompact n I d ≃* harrisUnitaryCompact n J (e d) where
  toFun g := ⟨harrisUnitaryReindex e d g.val, (harrisUnitaryReindex_mem_compact e d g.val).mpr g.2⟩
  invFun g := ⟨(harrisUnitaryReindex e d).symm g.val,
    (harrisUnitaryReindex_mem_compact e d _).mp (by
      simpa only [ContinuousMulEquiv.apply_symm_apply] using g.property)⟩
  left_inv g := Subtype.ext ((harrisUnitaryReindex e d).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((harrisUnitaryReindex e d).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (harrisUnitaryReindex e d) g.val h.val)

theorem harrisUnitaryCompactReindex_symm_val (k : harrisUnitaryCompact n J (e d)) :
    ((harrisUnitaryCompactReindex e d).symm k).val = (harrisUnitaryReindex e d).symm k.val :=
  rfl

/-- Reindex the complexified similitude Lie algebra, fixing its scalar factor. -/
def harrisLieReindex (n : ℕ) : HarrisLieAlgebra n I ≃ₗ⁅ℂ⁆ HarrisLieAlgebra n J :=
  ((AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ).prodCongr
    (familyReindex e ℂ (Matrix (Fin n) (Fin n) ℂ))).toLieEquiv

theorem harrisLieReindex_symm_witt {r : ℕ} (X : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) :
    (harrisLieReindex e (r + 2)).symm (harrisWittLie (e d) r X) = harrisWittLie d r X := by
  apply HarrisLieAlgebra.ext
  · rfl
  · funext i
    change (harrisWittLie (e d) r X).matrices (e i) = (harrisWittLie d r X).matrices i
    rw [harrisWittLie_matrices, harrisWittLie_matrices]
    by_cases hi : i = d
    · subst i
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by exact fun h => hi (e.injective h)), Pi.single_eq_of_ne hi]

theorem harrisMatrixReindex_symm_skew (Y : J → Mat) (hY : τ Y = -Y) :
    σ ((reindex).symm Y) = - (reindex).symm Y := by
  apply (reindex).injective
  rw [harrisMatrixReindex_involution, map_neg, AlgEquiv.apply_symm_apply, hY]

section Exponential

variable {J₀ : Type} [DecidableEq J₀] [Fintype J₀] [Fintype I] (e₀ : I ≃ J₀)

/-- The inverse chart reindexing takes the small matrix-group exponential
to the exponential of the corresponding skew matrix family. -/
theorem harrisUnitaryReindex_symm_exp_matrix (Y : HarrisUnitaryLieModel n J₀ (e₀ d)) :
    ((((harrisUnitaryReindex e₀ d).symm (harrisUnitaryExp n J₀ (e₀ d) Y)).val :
      (I → Mat)ˣ) : I → Mat) = exp ((harrisMatrixReindex e₀ n).symm (Y : J₀ → Mat)) := by
  let : CompleteSpace Mat := FiniteDimensional.complete ℂ Mat
  rw [harrisUnitaryReindex_symm_val]
  change (harrisMatrixReindex e₀ n).symm (harrisUnitaryMatrix (harrisUnitaryExp n J₀ (e₀ d) Y)) = _
  rw [harrisUnitaryMatrix_exp]
  exact NormedSpace.map_exp (harrisMatrixReindex e₀ n).symm
    (continuous_pi fun i => continuous_apply (e₀ i)) (Y : J₀ → Mat)

end Exponential

end Langlands.Shimura
