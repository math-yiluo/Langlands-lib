import Langlands.Representation.Archimedean.RankOneMatrixCoefficientTests
import Langlands.Representation.Archimedean.UnitaryFiniteAveraging
import Langlands.Representation.Archimedean.UnitaryMatrixDifferential

/-! # Averaged maps from finite-dimensional rank-one coefficients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.RankOneMatrixCoefficient

open MeasureTheory Langlands.Archimedean.BGChase
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {E : Type*}

local notation "M" => Matrix.unitaryGroup (Fin r) ℂ
local notation "Mid" => Matrix (Fin r) (Fin r) ℂ

section Coefficient

variable [AddCommGroup E] [Module ℂ E]

private def coefficientMap (A : Model r) (ℓ : A.middle.Space →ₗ[ℂ] ℂ) :
    A.middle.Space ⊗[ℂ] E →ₗ[ℂ] E :=
  (TensorProduct.lid ℂ E).toLinearMap.comp (LinearMap.rTensor E ℓ)

private theorem coefficientMap_tmul (A : Model r) (ℓ : A.middle.Space →ₗ[ℂ] ℂ)
    (w : A.middle.Space) (e : E) :
    coefficientMap A ℓ (w ⊗ₜ[ℂ] e) = ℓ w • e := rfl

end Coefficient

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Every nonzero finite-dimensional middle compact representation receives a
nonzero map from a middle tensor coefficient and a second copy of its vector
space. The infinitesimal middle action is on the first factor, and all operators
commuting with the compact action are carried by the second factor. -/
theorem exists_averaged_middle_intertwiner [Nontrivial E] (τ : Representation ℂ M E)
    (σ : Mid →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hτ : ∀ (v : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (τ k v))
    (hd : HasUnitaryMatrixDifferential τ σ.toLinearMap) :
    ∃ (A : Model r) (Q : A.middle.Space ⊗[ℂ] E →ₗ[ℂ] E), Q ≠ 0 ∧
      (∀ X w e, Q (A.middle.lie X w ⊗ₜ[ℂ] e) = σ X (Q (w ⊗ₜ[ℂ] e))) ∧
      (∀ B : Module.End ℂ E, (∀ k e, τ k (B e) = B (τ k e)) →
        ∀ w e, Q (w ⊗ₜ[ℂ] B e) = B (Q (w ⊗ₜ[ℂ] e))) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →ₗ[ℂ] ℂ, ℓ e ≠ 0 := by
    by_contra! h
    exact he ((Module.forall_dual_apply_eq_zero_iff ℂ e).mp h)
  let g : C(M, ℂ) := ⟨fun k => ℓ (τ k e), hτ e ℓ⟩
  have hg : g ≠ 0 := by
    intro h
    apply hℓ
    have h₁ := congrArg (fun f : C(M, ℂ) => f 1) h
    simpa [g] using h₁
  let μ : Measure M := unitaryProbabilityHaar
  obtain ⟨A, w, η, hn⟩ := exists_nonzero_middleCompact_integral μ g hg
  let ρ := (middleCompact A).tprod (Representation.trivial ℂ M E)
  have hρ (v : A.middle.Space ⊗[ℂ] E) (χ : (A.middle.Space ⊗[ℂ] E) →ₗ[ℂ] ℂ) :
      Continuous fun m => χ (ρ m v) :=
    continuous_coeff_tprod (middleCompact A) (Representation.trivial ℂ M E)
      (continuous_middleCompact_coeff A)
      (fun z f => by simpa only [Representation.trivial_apply] using
        (continuous_const : Continuous fun _ : M => f z)) v χ
  let s : A.middle.Space ⊗[ℂ] E →ₗ[ℂ] E := coefficientMap A η
  let Q := unitaryAverage μ ρ τ hρ hτ s
  have hQ (k : M) (z : A.middle.Space ⊗[ℂ] E) : Q (ρ k z) = τ k (Q z) :=
    unitaryAverage_intertwines μ ρ τ hρ hτ s k z
  refine ⟨A, Q, ?_, ?_, ?_⟩
  · intro h
    apply hn
    have heq := unitaryAverage_coeff μ ρ τ hρ hτ s (w ⊗ₜ[ℂ] e) ℓ
    change ℓ (Q (w ⊗ₜ[ℂ] e)) = _ at heq
    rw [h, LinearMap.zero_apply, map_zero] at heq
    rw [heq]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun m => by
      change testFunction A w η m * g m = ℓ (τ m (coefficientMap A η (ρ m⁻¹ (w ⊗ₜ[ℂ] e))))
      simp only [ρ, Representation.tprod_apply, TensorProduct.map_tmul, Representation.trivial_apply,
        coefficientMap_tmul, map_smul, smul_eq_mul, testFunction_apply, g, ContinuousMap.coe_mk]
  · intro X u v
    have hρd : HasUnitaryMatrixDifferential ρ
        (tensorLie A.middle.lie (0 : Mid →ₗ⁅ℂ⁆ Module.End ℂ E)).toLinearMap :=
      (finiteMatrix_hasUnitaryMatrixDifferential A.middle).tprod trivial_hasUnitaryMatrixDifferential
    have h := unitary_differentials_intertwine hρd hd Q hQ X (u ⊗ₜ[ℂ] v)
    simpa only [LieHom.coe_toLinearMap, tensorLie_tmul, zero_apply, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero] using h
  · intro B hB u v
    let L := LinearMap.lTensor A.middle.Space B
    have hL (m : M) (z : A.middle.Space ⊗[ℂ] E) : ρ m (L z) = L (ρ m z) := by
      induction z using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have hs (z : A.middle.Space ⊗[ℂ] E) : s (L z) = B (s z) := by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp only [s, L, LinearMap.lTensor_tmul, coefficientMap_tmul, map_smul]
      | add x y hx hy => simp only [map_add, hx, hy]
    exact unitaryAverage_intertwines_commuting μ ρ τ hρ hτ s L B hL hB hs (u ⊗ₜ[ℂ] v)

end Langlands.Archimedean.RankOneMatrixCoefficient
