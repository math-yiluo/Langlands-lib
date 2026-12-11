import Langlands.Representation.Compact.MatrixUnitarization
import Langlands.Representation.Unitary.DiscretePartCriteria
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Invariant complements for representations of compact groups

A finite-dimensional complex representation `σ_K` of a compact group `K` whose matrix
coefficients `k ↦ ℓ(σ_K(k) e)` are continuous is completely reducible: every `K`-stable
subspace `U` has a `K`-stable complement (`exists_isCompl_invariant`). The proof conjugates the
matrices of `σ_K` into the unitary group (Weyl's unitarian trick, `compactMatrixUnitarization`)
and takes the orthogonal complement of `U` for the transported Euclidean inner product.
-/

noncomputable section

namespace Langlands.CompactUnitary

open WithLp (toLp ofLp)

set_option autoImplicit false

/-- A unitary matrix preserves the inner product of `EuclideanSpace`. -/
theorem inner_toEuclideanLin_of_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M ∈ Matrix.unitaryGroup m ℂ) (x y : EuclideanSpace ℂ m) :
    inner ℂ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M y) = inner ℂ x y := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hM, Matrix.toLpLin_one, LinearMap.id_apply]

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- **Complete reducibility.** For a finite-dimensional representation `σ_K` of a compact group
`K` with continuous matrix coefficients, every `K`-stable subspace `U` has a `K`-stable
complement. -/
theorem exists_isCompl_invariant (σK : Representation ℂ K E)
    (hcont : ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (σK k e))
    (U : Submodule ℂ E) (hU : ∀ k, ∀ e ∈ U, σK k e ∈ U) :
    ∃ C : Submodule ℂ E, (∀ k, ∀ e ∈ C, σK k e ∈ C) ∧ IsCompl U C := by
  classical
  set m := Module.finrank ℂ E
  let b : Module.Basis (Fin m) ℂ E := Module.finBasis ℂ E
  let τ : K →* Matrix (Fin m) (Fin m) ℂ :=
    ((LinearMap.toMatrixAlgEquiv b : Module.End ℂ E ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
      Module.End ℂ E →* Matrix (Fin m) (Fin m) ℂ).comp σK
  have hτ : Continuous τ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h : (fun k => τ k i j) = fun k => (b.coord i) (σK k (b j)) := by
      funext k
      simp only [τ, MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply,
        LinearMap.toMatrixAlgEquiv_apply, Module.Basis.coord_apply]
    rw [h]
    exact hcont (b j) (b.coord i)
  obtain ⟨B, hB, hunit⟩ := compactMatrixUnitarization (K := K) (m := Fin m) τ hτ
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hBB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  let Ψ : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin B) (Matrix.toEuclideanLin B⁻¹)
      (by rw [← Matrix.toLpLin_mul_same, hBB, Matrix.toLpLin_one])
      (by rw [← Matrix.toLpLin_mul_same, hBB', Matrix.toLpLin_one])
  let Φ : E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    b.equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm ≪≫ₗ Ψ
  -- in the new coordinates `σ_K(k)` is the unitary matrix `B τ(k) B⁻¹`
  have hkey : ∀ k e, Φ (σK k e) = Matrix.toEuclideanLin (B * τ k * B⁻¹) (Φ e) := by
    intro k e
    have hrepr : b.equivFun (σK k e) = Matrix.mulVec (τ k) (b.equivFun e) := by
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
        ← LinearMap.toMatrix_mulVec_repr b b]
      rfl
    have hΦ : ∀ e, Φ e = Matrix.toEuclideanLin B (toLp 2 (b.equivFun e)) := fun e => rfl
    rw [hΦ, hΦ, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply (Matrix.toEuclideanLin B⁻¹),
      ← Matrix.toLpLin_mul_same, hBB', Matrix.toLpLin_one, LinearMap.id_apply, hrepr]
    rfl
  have hΦinv : ∀ k e, Φ e = Matrix.toEuclideanLin (B * τ k * B⁻¹) (Φ (σK k⁻¹ e)) := by
    intro k e
    rw [← hkey, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  set U' : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := U.map (Φ : E →ₗ[ℂ] _) with hU'
  refine ⟨U'ᗮ.comap (Φ : E →ₗ[ℂ] _), fun k e he => ?_, ?_⟩
  · rw [Submodule.mem_comap] at he ⊢
    rw [LinearEquiv.coe_coe, hkey, Submodule.mem_orthogonal]
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearEquiv.coe_coe, hΦinv k u, inner_toEuclideanLin_of_mem_unitaryGroup (hunit k)]
    exact (Submodule.mem_orthogonal _ _).mp he _ ⟨_, hU k⁻¹ u hu, rfl⟩
  · have h := Submodule.isCompl_orthogonal (K := U')
    have h' := ((Submodule.orderIsoMapComap Φ).symm.isCompl_iff).mp h
    rwa [Submodule.orderIsoMapComap_symm_apply, Submodule.orderIsoMapComap_symm_apply, hU',
      Submodule.comap_map_eq_of_injective Φ.injective] at h'

end Langlands.CompactUnitary
