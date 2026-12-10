import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignTensor
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignUnitary
import Langlands.Representation.RealReductive.Representation

noncomputable section

set_option autoImplicit false

universe w

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.LinearLieGroup
open Langlands.Archimedean Langlands.Representation.GLHighestWeight
open scoped Matrix Kronecker

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

/-! ## Representations by matrices -/

section MatrixMonoid

variable {G : Type*} [Monoid G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The representation on `ι → ℂ` of a homomorphism into the multiplicative monoid of
matrices. -/
def matrixMonoidRep (ρ : G →* Matrix ι ι ℂ) : Representation ℂ G (ι → ℂ) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by
    show Matrix.toLin' (ρ 1) = 1
    rw [map_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    show Matrix.toLin' (ρ (g * h)) = Matrix.toLin' (ρ g) * Matrix.toLin' (ρ h)
    rw [map_mul, Matrix.toLin'_mul]
    rfl

theorem matrixMonoidRep_apply (ρ : G →* Matrix ι ι ℂ) (g : G) (v : ι → ℂ) :
    matrixMonoidRep ρ g v = ρ g *ᵥ v := rfl

/-- The Kronecker product of two matrix representations. -/
def kronHom (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup ι ℂ) : G →* Matrix (ι × ι) (ι × ι) ℂ where
  toFun g := (ρ₁ g).val ⊗ₖ (ρ₂ g).val
  map_one' := by simp only [map_one, Units.val_one, Matrix.one_kronecker_one]
  map_mul' g h := by simp only [map_mul, Units.val_mul, Matrix.mul_kronecker_mul]

theorem kronHom_apply (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup ι ℂ) (g : G) :
    kronHom ρ₁ ρ₂ g = (ρ₁ g).val ⊗ₖ (ρ₂ g).val := rfl

end MatrixMonoid

/-! ## The twisted second factor -/

variable {m : ℕ}

/-- The antidiagonal permutation matrix as an element of `GL_n(ℂ)`. -/
def revUnit : ComplexGroup (m + 1) where
  val := fun _ => revMatrix
  inv := fun _ => revMatrix
  val_inv := funext fun _ => revMatrix_mul_revMatrix
  inv_val := funext fun _ => revMatrix_mul_revMatrix

/-- The signature matrix `J` as an element of `GL_n(ℂ)`. -/
def signatureUnit (p : ℕ) : ComplexGroup (m + 1) where
  val := fun _ => signatureMatrix (m + 1) p
  inv := fun _ => signatureMatrix (m + 1) p
  val_inv := funext fun _ => signatureMatrix_sq (m + 1) p
  inv_val := funext fun _ => signatureMatrix_sq (m + 1) p

/-- The element `v = w J` of `GL_n(ℂ)`. -/
def twistUnit (p : ℕ) : ComplexGroup (m + 1) := revUnit * signatureUnit p

/-- The homomorphism `ψ(g) = v θ(g) v⁻¹`, `v = w J`. -/
def dualHom (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1))) (p : ℕ) :
    ComplexGroup (m + 1) →* ComplexGroup (m + 1) :=
  (MulAut.conj (twistUnit p)).toMonoidHom.comp σ.inverseUnits.toMonoidHom

theorem dualHom_apply (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1))) (p : ℕ)
    (g : ComplexGroup (m + 1)) :
    dualHom σ p g = twistUnit p * σ.inverseUnits g * (twistUnit p)⁻¹ := rfl

section Signature

variable {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1)))
  (hσ : ∀ X : MatrixAlgebra (m + 1),
    σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)

include hσ in
/-- `ψ(g) = w (g*)⁻¹ w`. -/
theorem matrixOf_dualHom (g : ComplexGroup (m + 1)) :
    matrixOf (dualHom σ p g) = revMatrix * star (matrixOf g⁻¹) * revMatrix := by
  have h : matrixOf (dualHom σ p g) = (revMatrix * signatureMatrix (m + 1) p) *
      σ ((g⁻¹ : ComplexGroup (m + 1)) : MatrixAlgebra (m + 1)) () *
      (signatureMatrix (m + 1) p * revMatrix) := rfl
  rw [h, hσ]
  have hJ := signatureMatrix_sq (m + 1) p
  simp only [mul_assoc]
  rw [← mul_assoc (signatureMatrix (m + 1) p) (signatureMatrix (m + 1) p), hJ, one_mul,
    ← mul_assoc (signatureMatrix (m + 1) p) (signatureMatrix (m + 1) p), hJ, one_mul]
  rfl

include hσ in
theorem matrixOf_dualHom_apply (g : ComplexGroup (m + 1)) (a b : Fin (m + 1)) :
    matrixOf (dualHom σ p g) a b = starRingEnd ℂ (matrixOf g⁻¹ b.rev a.rev) := by
  rw [matrixOf_dualHom σ hσ, mul_revMatrix_apply, revMatrix_mul_apply, Matrix.star_apply]
  rfl

/-- The one-parameter subgroup `t ↦ exp (t X)` of `GL_n(ℂ)`. -/
abbrev expCurve (X : (⊤ : Submodule ℝ (MatrixAlgebra (m + 1)))) (t : ℝ) : ComplexGroup (m + 1) :=
  ((isExpLieAlgebra_top (𝔸 := MatrixAlgebra (m + 1))).expG (t • X) : ComplexGroup (m + 1))

include hσ in
/-- The entries of `ψ(exp (t X))` have the entries of `-w X̄ᵀ w` as derivatives at `0`. -/
theorem hasDerivAt_dualHom (X : (⊤ : Submodule ℝ (MatrixAlgebra (m + 1)))) (a b : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => matrixOf (dualHom σ p (expCurve X t)) a b)
      ((-revTranspose (((X : MatrixAlgebra (m + 1)) ()).map (starRingEnd ℂ))) a b) 0 := by
  simp only [matrixOf_dualHom_apply σ hσ]
  have h := (hasDerivAt_exp_entry (-(X : MatrixAlgebra (m + 1))) b.rev a.rev).star
  convert h using 1
  · funext t
    change starRingEnd ℂ (NormedSpace.exp (-(t • (X : MatrixAlgebra (m + 1)))) () b.rev a.rev) =
      star (NormedSpace.exp (t • -(X : MatrixAlgebra (m + 1))) () b.rev a.rev)
    rw [smul_neg]
    rfl
  · simp [revTranspose]

end Signature

/-! ## The tensor model of `GL_n(ℂ)` -/

section TensorGroup

variable (κ : Fin (m + 1) → ℤ) {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1)))

/-- The matrices `M(g) ⊗ M(ψ(g))` of the tensor model. -/
def tensorHom (p : ℕ) :
    ComplexGroup (m + 1) →* Matrix (Fin (modelDim κ) × Fin (modelDim κ))
      (Fin (modelDim κ) × Fin (modelDim κ)) ℂ :=
  kronHom (modelHom κ) ((modelHom κ).comp (dualHom σ p))

/-- The tensor model `g ↦ M(g) ⊗ M(ψ(g))` of `GL_n(ℂ)`. -/
def tensorRep (p : ℕ) :
    Representation ℂ (ComplexGroup (m + 1)) (Fin (modelDim κ) × Fin (modelDim κ) → ℂ) :=
  matrixMonoidRep (tensorHom κ σ p)

theorem tensorRep_apply (g : ComplexGroup (m + 1)) (v : Fin (modelDim κ) × Fin (modelDim κ) → ℂ) :
    tensorRep κ σ p g v = tensorHom κ σ p g *ᵥ v := rfl

variable (hσ : ∀ X : MatrixAlgebra (m + 1),
    σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)

include hσ in
/-- The derivative of the tensor model along `t ↦ exp (t X)` is the tensor Lie model at the
complexification of `X`. -/
theorem hasDerivAt_tensorHom (X : (⊤ : Submodule ℝ (MatrixAlgebra (m + 1))))
    (x y : Fin (modelDim κ) × Fin (modelDim κ)) :
    HasDerivAt (fun t : ℝ => tensorHom κ σ p (expCurve X t) x y)
      (tensorLieMatrix κ (complexification (X : MatrixAlgebra (m + 1))) x y) 0 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hc := isComplexTangent_expG X
  have hc0 : expCurve X 0 = 1 := hc.1
  have h1 := hasDerivAt_modelHom κ (γ := expCurve X) hc0 hc.2 x1 y1
  have h0' : dualHom σ p (expCurve X 0) = 1 := by rw [hc0, map_one]
  have h2 := hasDerivAt_modelHom κ (γ := fun t => dualHom σ p (expCurve X t)) h0'
    (hasDerivAt_dualHom σ hσ X) x2 y2
  have hv1 : (modelHom κ (expCurve X 0)).val = 1 := by rw [hc0, map_one, Units.val_one]
  have hv2 : (modelHom κ (dualHom σ p (expCurve X 0))).val = 1 := by
    rw [h0', map_one, Units.val_one]
  have h := h1.mul h2
  rw [hv1, hv2] at h
  refine h.congr_deriv ?_
  simp [tensorLieMatrix, complexification, Matrix.one_apply]

include hσ in
/-- An irreducible finite-dimensional representation of `GL_n(ℂ)` whose differential is
irreducible of highest weight `(κ, -w₀κ)` is isomorphic to the tensor model. -/
theorem exists_equiv_tensorRep (hκ : Antitone κ)
    (F : HilbertRepresentation.{0, w} (ComplexGroup (m + 1))) [FiniteDimensional ℂ F.Space]
    (ξF : HarrisUnitaryLieAlgebra (m + 1) Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (hirr : IsIrreducibleLieRepresentation ξF)
    (hhw : IsHarrisUnitaryHighestWeight ξF (fun b => baseChangeWeight κ (!b)))
    (hdiff : ∀ (c : ℝ → ComplexGroup (m + 1)) (X : MatrixAlgebra (m + 1)), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξF (complexification X) x) 0) :
    ∃ e : F.Space ≃ₗ[ℂ] (Fin (modelDim κ) × Fin (modelDim κ) → ℂ),
      ∀ g x, e (F.action g x) = tensorRep κ σ p g (e x) := by
  obtain ⟨e, he⟩ := exists_equiv_of_harrisUnitaryHighestWeight ξF (tensorLie κ) hirr
    (tensorLie_irreducible κ) _ hhw (tensorLie_highestWeight κ hκ)
  let h := isExpLieAlgebra_top (𝔸 := MatrixAlgebra (m + 1))
  let ρ : Representation ℂ (⊤ : Subgroup (ComplexGroup (m + 1))) F.Space :=
    { toFun := fun g => (F.action g).toLinearMap
      map_one' := by
        apply LinearMap.ext
        intro x
        simp
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro x
        simp }
  let τ : Representation ℂ (⊤ : Subgroup (ComplexGroup (m + 1)))
      (Fin (modelDim κ) × Fin (modelDim κ) → ℂ) :=
    (tensorRep κ σ p).comp (⊤ : Subgroup (ComplexGroup (m + 1))).subtype
  have hρ : ∀ (X : (⊤ : Submodule ℝ (MatrixAlgebra (m + 1)))) (v : F.Space)
      (ℓ : F.Space →ₗ[ℂ] ℂ), HasDerivAt (fun t : ℝ => ℓ (ρ (h.expG (t • X)) v))
        (ℓ (ξF (complexification (X : MatrixAlgebra (m + 1))) v)) 0 := by
    intro X v ℓ
    have hd := hdiff _ _ (isComplexTangent_expG X) v
    let ℓc : F.Space →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap ℓ).restrictScalars ℝ
    exact ℓc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hτ : ∀ (X : (⊤ : Submodule ℝ (MatrixAlgebra (m + 1))))
      (v : Fin (modelDim κ) × Fin (modelDim κ) → ℂ)
      (ℓ : (Fin (modelDim κ) × Fin (modelDim κ) → ℂ) →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => ℓ (τ (h.expG (t • X)) v))
        (ℓ (tensorLie κ (complexification (X : MatrixAlgebra (m + 1))) v)) 0 := by
    intro X v ℓ
    exact hasDerivAt_linear_mulVec (hasDerivAt_tensorHom κ σ hσ X) v ℓ
  refine ⟨e, fun g x => ?_⟩
  exact intertwines_of_isExpLieAlgebra h mem_connectedComponentOfOne_top ρ τ _ _ hρ hτ
    e.toLinearMap (fun X v => he _ v) ⟨g, Subgroup.mem_top g⟩ x

end TensorGroup

end Langlands.RealReductive.UnitaryEulerPoincare
