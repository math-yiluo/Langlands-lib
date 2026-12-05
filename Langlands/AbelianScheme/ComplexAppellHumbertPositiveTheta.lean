import Langlands.AbelianScheme.ComplexAppellHumbertPositiveMultipleStatement
import Langlands.AbelianScheme.ComplexTorusThetaEmbeddingProof
import Langlands.AbelianScheme.ComplexAmpleWeilFormReduction

/-! # The theta embedding associated to a positive Appell–Humbert form -/

noncomputable section

set_option autoImplicit false

namespace Langlands.AbelianScheme
namespace ComplexIntegralAlternatingForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} (F : ComplexIntegralAlternatingForm Λ)

/-- The Riemann convention interchanges the arguments of the positivity test, so the
real form and the lattice form both change sign. -/
def toRiemannForm
    (hpos : ∀ x : Fin d → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x) :
    ComplexRiemannForm Λ :=
  F.negRiemannForm hpos

/-- Natural multiples scale the real form and its integral restriction together. -/
def multiple (n : ℕ) : ComplexIntegralAlternatingForm Λ where
  integralForm := n • F.integralForm
  realForm := n • F.realForm
  integral_agreement v w := by
    simp only [LinearMap.smul_apply, nsmul_eq_mul, F.integral_agreement,
      Int.cast_mul, Int.cast_natCast]
  alternating := fun x => by simp [F.alternating.self_eq_zero]
  complex_invariant x y := by simp [F.complex_invariant]

private theorem thetaForm_apply
    (hpos : ∀ x : Fin d → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x)
    (x y : Fin d → ℂ) :
    ThetaForm.ofRiemann (F.toRiemannForm hpos) x y =
      2 * appellHumbertHermitian F.realForm x y := by
  rw [ThetaForm.ofRiemann_apply, appellHumbertHermitian]
  simp only [toRiemannForm, negRiemannForm, LinearMap.neg_apply, Complex.ofReal_neg]
  have h := (F.toRiemannForm hpos).realForm_I_smul_left x y
  simp only [toRiemannForm, negRiemannForm, LinearMap.neg_apply, neg_neg] at h
  rw [← Complex.ofReal_neg, ← neg_eq_iff_eq_neg.mp h]
  ring

private theorem thetaFactor_eq
    (hpos : ∀ x : Fin d → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x)
    (l : Λ) (z : Fin d → ℂ) :
    ((ThetaForm.ofRiemann (F.toRiemannForm hpos)).scale 3 three_ne_zero).factor l z =
      appellHumbertFactor (F.multiple 6).realForm (fun _ => 1) l z := by
  have hscale (x y : Fin d → ℂ) :
      appellHumbertHermitian (F.multiple 6).realForm x y =
        6 * appellHumbertHermitian F.realForm x y := by
    simp only [appellHumbertHermitian, multiple, LinearMap.smul_apply, nsmul_eq_mul,
      Complex.ofReal_mul, Nat.cast_ofNat]
    norm_num
    ring
  simp only [ThetaForm.factor, appellHumbertFactor, one_mul, ThetaForm.scale_apply,
    thetaForm_apply F hpos, hscale, Nat.cast_ofNat]
  congr 1
  ring

/-- The homogeneous coordinates of the theta embedding for a positive form have the
Appell–Humbert factor of its sixth multiple with constant semicharacter `1`. -/
theorem exists_appellHumbert_embedding [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hpos : ∀ x : Fin d → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x) :
    ∃ (N : ℕ) (θ : (Fin d → ℂ) → Fin (N + 1) → ℂ),
      Differentiable ℂ θ ∧ (∀ z, θ z ≠ 0) ∧
      (∀ z w, (∃ c : ℂ, θ w = c • θ z) ↔ z - w ∈ Λ) ∧
      (∀ (z v : Fin d → ℂ) (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0) ∧
      ∀ (l : Λ) (z : Fin d → ℂ), θ (z + l) =
        appellHumbertFactor (F.multiple 6).realForm (fun _ => 1) l z • θ z := by
  obtain ⟨N, θ, hθ, hθ0, hθΛ, hθimm, hfactor⟩ :=
    (ThetaForm.ofRiemann (F.toRiemannForm hpos)).exists_embedding_with_factor
  refine ⟨N, θ, hθ, hθ0, hθΛ, hθimm, fun l z => ?_⟩
  rw [hfactor l l.property z, thetaFactor_eq F hpos l z]

end ComplexIntegralAlternatingForm
end Langlands.AbelianScheme
