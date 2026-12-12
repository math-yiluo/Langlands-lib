import Langlands.Covering.KazhdanPatterson.KPSphericalModel
import Langlands.Covering.KazhdanPatterson.SphericalConvolution

/-! # Spherical eigenvalues of Hecke operators -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open Multiplicative Function

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel v m E C) (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ)
  (hω : ω (ofAdd 1) = M.χ M.tC)

local notation "K" => M.κ.range
local notation "Q" => E ⧸ (M.κ.range ⊔ M.ζ.range)

/-- The eigenvalue is the value at the identity of the translate sum on the spherical vector. -/
def sphericalEigenvalue (φ : E → ℂ) : ℂ :=
  sphericalHeckeAction K M.ζ φ (M.sphericalVector ω) 1

theorem sphericalEigenvalue_eq_finsum (φ : E → ℂ) :
    M.sphericalEigenvalue ω φ = ∑ᶠ x : Q, φ x.out * M.sphericalVector ω x.out := by
  simp only [sphericalEigenvalue, sphericalHeckeAction, one_mul]

include hω in
theorem sphericalVector_one : M.sphericalVector ω 1 = 1 := by
  simpa using M.sphericalVector_apply ω hω 1 1 1 1

include hω in
theorem isRightSpherical_sphericalVector : IsRightSpherical K M.ζ M.χ (M.sphericalVector ω) := by
  have h := M.isSemiSpherical_sphericalVector ω hω
  exact ⟨by rintro g _ ⟨k, rfl⟩; exact h.mul_κ g k, h.ζ_mul⟩

include hω in
/-- The right Hecke action preserves the eigenline with parameter `ω`. -/
theorem sphericalHeckeAction_sphericalVector {φ : E → ℂ}
    (hφ : IsSphericalHeckeFunction K M.ζ M.χ φ) (g : E) :
    sphericalHeckeAction K M.ζ φ (M.sphericalVector ω) g =
      M.sphericalEigenvalue ω φ * M.sphericalVector ω g := by
  have h := M.isSemiSpherical_sphericalVector ω hω
  have hr := sphericalHeckeAction_isRightSpherical K M.ζ_comm hφ
    (M.isRightSpherical_sphericalVector ω hω)
  refine M.eq_mul_sphericalVector ω hω ⟨?_, fun a k => hr.1 a _ ⟨k, rfl⟩, hr.2, ?_⟩ ?_ g
  · intro x a
    simp only [sphericalHeckeAction, mul_assoc, h.nU_mul]
  · intro d hd a
    simp only [sphericalHeckeAction, mul_assoc, h.diag_mul d hd]
  · intro b a
    unfold sphericalHeckeAction
    rw [mul_finsum]
    apply finsum_congr
    intro x
    rw [mul_assoc, M.sphericalVector_t_mul ω hω, mul_left_comm]

theorem sphericalEigenvalue_smul (c : ℂ) (φ : E → ℂ) :
    M.sphericalEigenvalue ω (c • φ) = c * M.sphericalEigenvalue ω φ := by
  simp only [sphericalEigenvalue_eq_finsum, Pi.smul_apply, smul_eq_mul, mul_finsum, mul_assoc]

variable [TopologicalSpace E] [IsTopologicalGroup E] (hK : IsCompact (M.κ.range : Set E))
  (hKo : IsOpen (M.κ.range : Set E))

include hK hKo in
theorem sphericalEigenvalue_add {φ ψ : E → ℂ}
    (hφ : IsSphericalHeckeFunction K M.ζ M.χ φ) (hψ : IsSphericalHeckeFunction K M.ζ M.χ ψ) :
    M.sphericalEigenvalue ω (φ + ψ) = M.sphericalEigenvalue ω φ + M.sphericalEigenvalue ω ψ := by
  have hf (f : E → ℂ) (h : IsSphericalHeckeFunction K M.ζ M.χ f) :
      HasFiniteSupport (fun x : Q => f x.out * M.sphericalVector ω x.out) := by
    apply (finite_support_on_quotient K hK hKo h).subset
    intro x hx he
    exact hx (by simp [he])
  simp only [sphericalEigenvalue_eq_finsum, Pi.add_apply, add_mul]
  exact finsum_add_distrib (hf φ hφ) (hf ψ hψ)

include hK hKo hω in
/-- Spherical eigenvalues turn convolution into multiplication. -/
theorem sphericalEigenvalue_convolution {φ ψ : E → ℂ}
    (hφ : IsSphericalHeckeFunction K M.ζ M.χ φ) (hψ : IsSphericalHeckeFunction K M.ζ M.χ ψ) :
    M.sphericalEigenvalue ω (sphericalConvolution K M.ζ φ ψ) =
      M.sphericalEigenvalue ω φ * M.sphericalEigenvalue ω ψ := by
  unfold sphericalEigenvalue
  rw [sphericalHeckeAction_convolution K M.ζ_comm hK hKo hφ hψ
    (M.isRightSpherical_sphericalVector ω hω)]
  change (∑ᶠ x : Q, φ x.out * sphericalHeckeAction K M.ζ ψ (M.sphericalVector ω) (1 * x.out)) =
    (∑ᶠ x : Q, φ x.out * M.sphericalVector ω (1 * x.out)) * M.sphericalEigenvalue ω ψ
  rw [finsum_mul]
  apply finsum_congr
  intro x
  rw [M.sphericalHeckeAction_sphericalVector ω hω hψ, mul_assoc, mul_comm (M.sphericalEigenvalue ω ψ)]

end Langlands.KazhdanPatterson.CoverSphericalModel
