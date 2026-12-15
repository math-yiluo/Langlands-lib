import Langlands.Endoscopy.Parameter.SwapInvolutionStatement
import Langlands.Endoscopy.Parameter.AssociatedLStatement
import Langlands.Endoscopy.Parameter.TemperedSpecializationStatement
import Langlands.Weil.Local.Assembly

/-! # The arithmetic normalization on the p-adic Weil group -/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Weil.Local LocalKind

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The degree in the Library is geometric. The AGIKMS norm is `q` to that degree. -/
def padicNorm : WeilNorm (localWeilGroup F) := by
  let q : ℝ := Nat.card (localResidueField F)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.card_pos (α := localResidueField F))
  let powers : Weil.Degree →ₜ* ℝ :=
    { toFun := fun d => q ^ d.toAdd
      map_one' := zpow_zero q
      map_mul' := fun d e => zpow_add₀ hq.ne' d.toAdd e.toAdd
      continuous_toFun := continuous_of_discreteTopology }
  exact ⟨powers.comp (localDegree F), fun w => zpow_pos hq (localDegreeInt F w)⟩

/-- The square root is real and positive. -/
def padicHalfNorm : localWeilGroup F →ₜ* ℝ := (padicNorm F).half

theorem padicNorm_complex (w : localWeilGroup F) :
    ((padicNorm F).norm w : ℂ) = (localNormCharacter F w : ℂ)⁻¹ := by
  let q := Nat.card (localResidueField F)
  change (((q : ℝ) ^ (localDegree F w).toAdd : ℝ) : ℂ) =
    (normCharacter (localDegree F) q (Nat.card_pos (α := localResidueField F)) w : ℂ)⁻¹
  rw [normCharacter_apply, Complex.ofReal_zpow, Complex.ofReal_natCast, zpow_neg, inv_inv]

theorem padicHalfNorm_spec (w : localWeilGroup F) :
    0 < padicHalfNorm F w ∧ padicHalfNorm F w ^ 2 = (padicNorm F).norm w :=
  ⟨Real.sqrt_pos.mpr ((padicNorm F).positive w), Real.sq_sqrt ((padicNorm F).positive w).le⟩

theorem padicNorm_arithmetic :
    (padicNorm F).norm (localGeometricFrobenius F)⁻¹ = (Nat.card (localResidueField F) : ℝ)⁻¹ := by
  rw [map_inv]
  change ((Nat.card (localResidueField F) : ℝ) ^
    (localDegree F (localGeometricFrobenius F)).toAdd)⁻¹ = _
  simp [localGeometricFrobenius_degree]

/-- Evaluate the associated homomorphism on the actual local Weil group and Deligne factor. -/
def padicAssociatedHom {N : ℕ} (ψ : ARep nonarchimedean (localWeilGroup F) N) :
    localWeilGroup F × SL₂ →* ComplexGL N := associatedHom (padicNorm F) ψ.val

example {N : ℕ} (ψ : ARep nonarchimedean (localWeilGroup F) N) (w : localWeilGroup F) (d : SL₂) :
    padicAssociatedHom F ψ (w, d) = ψ.val ((w, d), Matrix.SpecialLinearGroup.diag2
      (padicHalfNorm F w : ℂ) (Complex.ofReal_ne_zero.mpr (padicHalfNorm_spec F w).1.ne')) := rfl

/- Applications of the three statements to this norm and group. -/
variable (N : ℕ)
example (h : AssociatedLStatement nonarchimedean (localWeilGroup F) N (padicNorm F))
    (ψ : ARep nonarchimedean (localWeilGroup F) N) : IsL (k := nonarchimedean)
      (W := localWeilGroup F) (padicAssociatedHom F ψ) := (h.exists.choose_spec ψ).choose
example (h : TemperedSpecializationStatement nonarchimedean (localWeilGroup F) N (padicNorm F))
    (ψ : ARep nonarchimedean (localWeilGroup F) N) (ht : TemperedA ψ)
    (w : localWeilGroup F) (d : SL₂) : padicAssociatedHom F ψ (w, d) = ψ.val ((w, d), 1) :=
  DFunLike.congr_fun (h.1 ψ ht).1 (w, d)
example (h : SwapInvolutionStatement (localWeilGroup F) N)
    (c : AClass nonarchimedean (localWeilGroup F) N) : swapClass (swapClass c) = c := h c

end Langlands.Endoscopy.Parameter
