import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignTensorGroup
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignDominance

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

variable {m : ℕ} (κ : Fin (m + 1) → ℤ) {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1)))

/-! ## The intertwining matrix of the twist -/

/-- The matrix `S = (M(v⁻¹) ⊗ M(v)) P` on the tensor model, `P` the flip of the factors. -/
def twistMatrix (p : ℕ) :
    Matrix (Fin (modelDim κ) × Fin (modelDim κ)) (Fin (modelDim κ) × Fin (modelDim κ)) ℂ :=
  ((modelHom κ (twistUnit p)⁻¹).val ⊗ₖ (modelHom κ (twistUnit p)).val) * swapMatrix

/-- `(A ⊗ B) P (C ⊗ D) = (A D ⊗ B C) P`. -/
theorem kronecker_mul_swapMatrix_mul_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℂ) :
    (A ⊗ₖ B) * swapMatrix * (C ⊗ₖ D) = ((A * D) ⊗ₖ (B * C)) * swapMatrix := by
  rw [mul_assoc, swapMatrix_mul_kronecker, ← mul_assoc, ← Matrix.mul_kronecker_mul]

theorem twistMatrix_mul_twistMatrix : twistMatrix κ p * twistMatrix κ p = 1 := by
  unfold twistMatrix
  rw [← mul_assoc, kronecker_mul_swapMatrix_mul_kronecker, mul_assoc, swapMatrix_mul_swapMatrix,
    mul_one, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel,
    mul_inv_cancel, map_one, Units.val_one, Matrix.one_kronecker_one]

/-- `S T(g) = T(θ g) S` for the tensor model `T`. -/
theorem twistMatrix_mul_tensorHom (g : ComplexGroup (m + 1)) :
    twistMatrix κ p * tensorHom κ σ p g =
      tensorHom κ σ p (σ.inverseUnits g) * twistMatrix κ p := by
  have hθ : σ.inverseUnits (σ.inverseUnits g) = g := σ.inverseUnits.left_inv g
  have h1 : (twistUnit p)⁻¹ * dualHom σ p g = σ.inverseUnits g * (twistUnit p)⁻¹ := by
    rw [dualHom_apply]
    group
  have h2 : twistUnit p * g = dualHom σ p (σ.inverseUnits g) * twistUnit p := by
    rw [dualHom_apply, hθ]
    group
  have hT : ∀ h, tensorHom κ σ p h =
      (modelHom κ h).val ⊗ₖ (modelHom κ (dualHom σ p h)).val := fun _ => rfl
  unfold twistMatrix
  rw [hT, hT, kronecker_mul_swapMatrix_mul_kronecker, ← mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, h1, h2]

/-! ## Commuting with the tensor model -/

/-- A matrix commuting with the tensor model of `GL_n(ℂ)` commutes with the tensor Lie model. -/
theorem commute_tensorLieMatrix_of_commute
    (hσ : ∀ X : MatrixAlgebra (m + 1),
      σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)
    (D : Matrix (Fin (modelDim κ) × Fin (modelDim κ)) (Fin (modelDim κ) × Fin (modelDim κ)) ℂ)
    (hD : ∀ g, D * tensorHom κ σ p g = tensorHom κ σ p g * D)
    (Y : HarrisUnitaryLieAlgebra (m + 1) Bool) :
    D * tensorLieMatrix κ Y = tensorLieMatrix κ Y * D := by
  have hX : ∀ X : MatrixAlgebra (m + 1), D * tensorLieMatrix κ (complexification X) =
      tensorLieMatrix κ (complexification X) * D := by
    intro X
    let X' : (⊤ : Submodule ℝ (MatrixAlgebra (m + 1))) := ⟨X, Submodule.mem_top⟩
    ext x y
    have h1 : HasDerivAt (fun t : ℝ => (D * tensorHom κ σ p (expCurve X' t)) x y)
        ((D * tensorLieMatrix κ (complexification X)) x y) 0 := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun z _ => (hasDerivAt_tensorHom κ σ hσ X' z y).const_mul (D x z)
    have h2 : HasDerivAt (fun t : ℝ => (tensorHom κ σ p (expCurve X' t) * D) x y)
        ((tensorLieMatrix κ (complexification X) * D) x y) 0 := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun z _ => (hasDerivAt_tensorHom κ σ hσ X' x z).mul_const (D z y)
    have hf : (fun t : ℝ => (D * tensorHom κ σ p (expCurve X' t)) x y) =
        fun t : ℝ => (tensorHom κ σ p (expCurve X' t) * D) x y := by
      funext t
      rw [hD]
    rw [hf] at h1
    exact h1.unique h2
  let A := Y.matrices false
  let B := (Y.matrices true).map (starRingEnd ℂ)
  let X₁ : MatrixAlgebra (m + 1) := fun _ => (2 : ℂ)⁻¹ • (A + B)
  let X₂ : MatrixAlgebra (m + 1) := fun _ => (-(Complex.I * (2 : ℂ)⁻¹)) • (A - B)
  have hY : Y = complexification X₁ + Complex.I • complexification X₂ := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    have hB : B.map (starRingEnd ℂ) = Y.matrices true := by
      ext i j
      simp [B]
    cases b
    · simp only [complexification, HarrisUnitaryLieAlgebra.matrices_add,
        HarrisUnitaryLieAlgebra.matrices_smul, HarrisUnitaryLieAlgebra.matrices_mk, Pi.add_apply,
        Pi.smul_apply, Bool.false_eq_true, ite_false, X₁, X₂, A]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp only [complexification, HarrisUnitaryLieAlgebra.matrices_add,
        HarrisUnitaryLieAlgebra.matrices_smul, HarrisUnitaryLieAlgebra.matrices_mk, Pi.add_apply,
        Pi.smul_apply, ite_true, X₁, X₂]
      rw [← hB]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
        smul_eq_mul, map_add, map_mul, map_sub, map_neg, map_inv₀, Complex.conj_I, map_ofNat]
      ring_nf
      rw [Complex.I_sq]
      ring
  rw [hY, tensorLieMatrix_add, tensorLieMatrix_smul, mul_add, add_mul, hX, Matrix.mul_smul,
    Matrix.smul_mul, hX]

/-- A matrix commuting with the tensor model is a scalar. -/
theorem exists_eq_scalar_of_commute
    (hσ : ∀ X : MatrixAlgebra (m + 1),
      σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)
    (D : Matrix (Fin (modelDim κ) × Fin (modelDim κ)) (Fin (modelDim κ) × Fin (modelDim κ)) ℂ)
    (hD : ∀ g, D * tensorHom κ σ p g = tensorHom κ σ p g * D) :
    ∃ μ : ℂ, D = μ • 1 := by
  have hle : Algebra.adjoin ℂ (Set.range (tensorLieMatrix κ)) ≤
      Subalgebra.centralizer ℂ {D} := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨Y, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact commute_tensorLieMatrix_of_commute κ σ hσ D hD Y
  rw [adjoin_range_tensorLieMatrix] at hle
  have hc : ∀ M, Commute M D := fun M => by
    have hM := hle (Algebra.mem_top (x := M))
    rw [Subalgebra.mem_centralizer_iff] at hM
    exact (hM D (Set.mem_singleton D)).symm
  obtain ⟨μ, hμ⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => hc _
  refine ⟨μ, ?_⟩
  rw [← hμ, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-! ## The sign -/

/-- The sign of an extension `θ_F`, `θ_F² = 1`, of the representation `F` of `GL_n(ℂ)` of highest
weight `(κ, -w₀κ)` to `θ`, for `n = m + 1`: `tr(F(δ) θ_F) = ε tr ξK(γ)` whenever `N δ` is
conjugate to `γ ∈ U(p, q)`. -/
theorem sign_exists_succ
    (hσ : ∀ X : MatrixAlgebra (m + 1),
      σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)
    (W : Type) [AddCommGroup W] [Module ℂ W] (ξK : Representation ℂ σ.unitary W)
    (ξ : HarrisUnitaryLieAlgebra (m + 1) Unit →ₗ⁅ℂ⁆ Module.End ℂ W)
    [FiniteDimensional ℂ W] (hirr : IsIrreducibleLieRepresentation ξ)
    (hhw : IsHarrisUnitaryHighestWeight ξ (fun _ => κ)) (hdiff : IsUnitaryDifferential σ ξK ξ)
    (F : HilbertRepresentation.{0, w} (ComplexGroup (m + 1))) [FiniteDimensional ℂ F.Space]
    (ξF : HarrisUnitaryLieAlgebra (m + 1) Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (hirrF : IsIrreducibleLieRepresentation ξF)
    (hhwF : IsHarrisUnitaryHighestWeight ξF (fun b => baseChangeWeight κ (!b)))
    (hdiffF : ∀ (c : ℝ → ComplexGroup (m + 1)) (X : MatrixAlgebra (m + 1)),
      IsComplexTangent c X →
        ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξF (complexification X) x) 0)
    (θF : F.Space →L[ℂ] F.Space)
    (hθF : ∀ g : ComplexGroup (m + 1), θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF)
    (hθF2 : θF ∘L θF = ContinuousLinearMap.id ℂ F.Space) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ (δ : ComplexGroup (m + 1)) (γ : σ.unitary),
        IsConj (σ.twistedNorm δ) (γ : ComplexGroup (m + 1)) →
          LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap =
            ε * LinearMap.trace ℂ W (ξK γ) := by
  have hκ := antitone_of_isHarrisUnitaryHighestWeight ξ κ hhw
  obtain ⟨e, he⟩ := exists_equiv_tensorRep κ σ hσ hκ F ξF hirrF hhwF hdiffF
  set T := tensorHom κ σ p with hTdef
  set S := twistMatrix κ p with hSdef
  -- the conjugate of `F(g)`
  have hconjF : ∀ g, e.conj (F.action g).toLinearMap = Matrix.toLin' (T g) := by
    intro g
    apply LinearMap.ext
    intro w
    rw [LinearEquiv.conj_apply_apply, ContinuousLinearMap.coe_coe, he, LinearEquiv.apply_symm_apply]
    rfl
  -- the matrix of `θ_F`
  set C := LinearMap.toMatrix' (e.conj θF.toLinearMap) with hCdef
  have hCl : Matrix.toLin' C = e.conj θF.toLinearMap := Matrix.toLin'_toMatrix' _
  have hCT : ∀ g, C * T g = T (σ.inverseUnits g) * C := by
    intro g
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hCl, ← hconjF, ← hconjF, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
      ← LinearEquiv.conj_comp]
    congr 1
    have h := congrArg ContinuousLinearMap.toLinearMap (hθF g)
    exact h
  have hCC : C * C = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hCl, Matrix.toLin'_one,
      ← LinearEquiv.conj_comp]
    have h := congrArg ContinuousLinearMap.toLinearMap hθF2
    rw [ContinuousLinearMap.toLinearMap_comp] at h
    rw [h]
    exact LinearEquiv.conj_id e
  -- `S C` commutes with the tensor model
  have hD : ∀ g, (S * C) * T g = T g * (S * C) := by
    intro g
    have hθ : σ.inverseUnits (σ.inverseUnits g) = g := σ.inverseUnits.left_inv g
    rw [mul_assoc, hCT, ← mul_assoc, hSdef, hTdef, twistMatrix_mul_tensorHom, mul_assoc, hθ]
  obtain ⟨μ, hμ⟩ := exists_eq_scalar_of_commute κ σ hσ (S * C) hD
  have hSS : S * S = 1 := twistMatrix_mul_twistMatrix κ
  have hCμ : C = μ • S := by
    calc C = (S * S) * C := by rw [hSS, one_mul]
      _ = S * (S * C) := by rw [mul_assoc]
      _ = μ • S := by rw [hμ, Matrix.mul_smul, mul_one]
  have hne : Nonempty (Fin (modelDim κ) × Fin (modelDim κ)) :=
    ⟨(⟨0, hwDim_pos (modelExp κ)⟩, ⟨0, hwDim_pos (modelExp κ)⟩)⟩
  have hμμ : μ * μ = 1 := by
    obtain ⟨x⟩ := hne
    have h := congrFun (congrFun hCC x) x
    rw [hCμ, Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul] at h
    simpa using h
  refine ⟨μ, mul_self_eq_one_iff.mp hμμ, fun δ γ hγ => ?_⟩
  -- the trace identity
  have htr : LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap =
      μ * Matrix.trace ((modelHom κ (σ.twistedNorm δ)).val) := by
    rw [← LinearMap.trace_conj' _ e, ContinuousLinearMap.toLinearMap_comp, LinearEquiv.conj_comp,
      hconjF, ← hCl, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, hCμ,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hT : T δ = (modelHom κ δ).val ⊗ₖ (modelHom κ (dualHom σ p δ)).val := rfl
    rw [hT, hSdef, twistMatrix, ← mul_assoc, ← Matrix.mul_kronecker_mul,
      trace_kronecker_mul_swapMatrix, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      ← map_mul, ← map_mul, ← map_mul, dualHom_apply]
    congr 3
    show δ * (twistUnit p)⁻¹ * (twistUnit p * σ.inverseUnits δ * (twistUnit p)⁻¹ * twistUnit p) =
      δ * σ.inverseUnits δ
    group
  rw [htr, trace_eq_modelHom_unitary σ hσ κ ξK ξ hirr hhw hdiff γ]
  congr 1
  obtain ⟨c, hc⟩ := isConj_iff.mp hγ
  rw [← hc, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
    ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]

end Langlands.RealReductive.UnitaryEulerPoincare
