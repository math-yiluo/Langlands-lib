import Langlands.Representation.Archimedean.LowestKTypeVector

/-!
# Lowest `U(n)`-type vectors of arbitrary complex principal series

A `U(n)`-equivariant linear map between `(𝔤𝔩_n(ℂ), U(n))`-modules commutes with the action of
the skew-Hermitian matrices, hence with the complexified compact action. Transporting the sorted
lowest `U(n)`-type vector of `LowestKTypeVector` along the `U(n)`-equivariant map
`ComplexPermutation.permKMap`, which rearranges the characters, gives for every list of
characters a highest weight vector whose restriction to `U(n)` is `κ ↦ M(P κ)`, `M` a minor
monomial and `P` a permutation matrix.
-/

noncomputable section

open Matrix Finset
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.LowestKType

open ComplexLowestKType ComplexMinorProduct ComplexPermutation
open Langlands.LocalFactor.Archimedean

variable {n : ℕ}

section Equivariant

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  {ρ₁ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V₁}
  {π₁ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V₁}
  {ρ₂ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V₂}
  {π₂ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V₂}

/-- A `U(n)`-equivariant linear map commutes with the action of skew-Hermitian matrices. -/
theorem map_lie_of_equivariant (h₁ : IsComplexGKModule n ρ₁ π₁) (h₂ : IsComplexGKModule n ρ₂ π₂)
    (Ψ : V₁ →ₗ[ℂ] V₂) (hΨ : ∀ k v, Ψ (ρ₁ k v) = ρ₂ k (Ψ v)) {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : star Y = -Y) (v : V₁) :
    Ψ (π₁ ((1 : ℂ) ⊗ₜ[ℝ] Y) v) = π₂ ((1 : ℂ) ⊗ₜ[ℝ] Y) (Ψ v) := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
  have hk0 : skewExp ((0 : ℝ) • Y) (star_real_smul_of_skew hY 0) = 1 := skewExp_zero_smul hY
  have h1 := hasDerivAt_skewExp h₁ hY (ℓ ∘ₗ Ψ) v 0
  have h2 := hasDerivAt_skewExp h₂ hY ℓ (Ψ v) 0
  rw [hk0, map_one, Module.End.one_apply] at h1 h2
  have hfun : (fun t : ℝ => (ℓ ∘ₗ Ψ) (ρ₁ (skewExp (t • Y) (star_real_smul_of_skew hY t)) v)) =
      fun t : ℝ => ℓ (ρ₂ (skewExp (t • Y) (star_real_smul_of_skew hY t)) (Ψ v)) := by
    funext t
    simp only [LinearMap.comp_apply, hΨ]
  rw [hfun] at h1
  have := h1.unique h2
  simp only [LinearMap.comp_apply] at this
  rw [map_sub, this, sub_self]

/-- A `U(n)`-equivariant linear map commutes with the complexified compact action. -/
theorem map_complexCompactAction_of_equivariant (h₁ : IsComplexGKModule n ρ₁ π₁)
    (h₂ : IsComplexGKModule n ρ₂ π₂) (Ψ : V₁ →ₗ[ℂ] V₂) (hΨ : ∀ k v, Ψ (ρ₁ k v) = ρ₂ k (Ψ v))
    (Z : Matrix (Fin n) (Fin n) ℂ) (v : V₁) :
    Ψ (complexCompactAction π₁ Z v) = complexCompactAction π₂ Z (Ψ v) := by
  rw [complexCompactAction_apply, complexCompactAction_apply, map_add, map_smul,
    map_lie_of_equivariant h₁ h₂ Ψ hΨ (star_skewPart Z),
    map_lie_of_equivariant h₁ h₂ Ψ hΨ (star_imPart Z)]

/-- Injective `U(n)`-equivariant maps carry highest weight vectors to highest weight vectors. -/
theorem isHighestWeightVector_map (h₁ : IsComplexGKModule n ρ₁ π₁)
    (h₂ : IsComplexGKModule n ρ₂ π₂) (Ψ : V₁ →ₗ[ℂ] V₂) (hΨ : ∀ k v, Ψ (ρ₁ k v) = ρ₂ k (Ψ v))
    (hinj : Function.Injective Ψ) {μ : Fin n → ℂ} {v : V₁}
    (hv : GLPRV.IsHighestWeightVector (complexCompactAction π₁) μ v) :
    GLPRV.IsHighestWeightVector (complexCompactAction π₂) μ (Ψ v) := by
  refine ⟨fun h => hv.1 (hinj (h.trans (map_zero Ψ).symm)), fun p q hpq => ?_, fun p => ?_⟩
  · rw [← map_complexCompactAction_of_equivariant h₁ h₂ Ψ hΨ, hv.2.1 p q hpq, map_zero]
  · rw [← map_complexCompactAction_of_equivariant h₁ h₂ Ψ hΨ, hv.2.2 p, map_smul]

end Equivariant

/-! ## The rearranged lowest `U(n)`-type vector -/

/-- On `U(n)`, `permKMap d σ f` is `κ ↦ f(P κ)`. -/
theorem permKMap_apply_unitary (d : Fin n → ComplexCharacterData) (σ : Equiv.Perm (Fin n))
    (f : SF n (List.ofFn d)) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    ((permKMap d σ f : SF n (List.ofFn fun k => d (σ.symm k))) :
        Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits (permUnitary σ * κ)) := by
  rw [permKMap_coe, permFunction, frobeniusFunction_eq (isTorusEigenfunctional_evalPerm d σ) _ f _
    κ Matrix.blockTriangular_one isUnit_one (by rw [Matrix.one_mul]; rfl), borelChar_one, one_mul,
    evalPerm, kFiniteEval_apply, complexStandardRep_apply_apply, map_mul]

theorem complexStandardRep_permKMap (d : Fin n → ComplexCharacterData) (σ : Equiv.Perm (Fin n))
    (k : Matrix.unitaryGroup (Fin n) ℂ) (f : SF n (List.ofFn d)) :
    permKMap d σ (complexStandardRep n (List.ofFn d) k f) =
      complexStandardRep n (List.ofFn fun k => d (σ.symm k)) k (permKMap d σ f) :=
  permKMap_equivariant d σ k f

/-- **The lowest `U(n)`-type vector.** Let `b` be characters and `σ` a permutation such that the
weights of `b ∘ σ` are the minor weights of `(c, e)`. Then the `U(n)`-finite functions of the
standard module of `b` contain a highest weight vector of weight `p ↦ e + ∑_{j ≥ p} c_j` for the
complexified compact action, whose restriction to `U(n)` is `κ ↦ M(P_σ κ)`. -/
theorem exists_lowestVector (b : Fin n → ComplexCharacterData) (σ : Equiv.Perm (Fin n))
    (c : Fin n → ℕ) (e : ℤ) (hw : ∀ i, (b (σ i)).weight = minorWeight c e i) :
    ∃ f : SF n (List.ofFn b),
      (∀ κ : Matrix.unitaryGroup (Fin n) ℂ, (f : Langlands.GeneralLinear n ℂ → ℂ)
        (Unitary.toUnits κ) = minorMonomial c e
          (((permUnitary σ * κ : Matrix.unitaryGroup (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) ∧
      GLPRV.IsHighestWeightVector (complexCompactAction (complexStandardLie n (List.ofFn b)))
        (fun p => ((rightWt c e p : ℤ) : ℂ)) f := by
  set d : Fin n → ComplexCharacterData := fun i => b (σ i) with hd
  have hb : (fun k => d (σ.symm k)) = b := funext fun k => by simp [hd]
  obtain ⟨f₀, hf₀⟩ := exists_minorMonomial_vector d c e hw
  have hhw := isHighestWeightVector_minorVector (List.ofFn d) c e f₀ hf₀
  have hmap := isHighestWeightVector_map (isComplexGKModule_complexStandardModule n (List.ofFn d))
    (isComplexGKModule_complexStandardModule n (List.ofFn fun k => d (σ.symm k)))
    (permKMap d σ) (complexStandardRep_permKMap d σ) (permKMap_injective d σ) hhw
  have hval := permKMap_apply_unitary d σ f₀
  have key : ∀ B : List ComplexCharacterData, (List.ofFn fun k => d (σ.symm k)) = B →
      ∃ f : SF n B, (∀ κ : Matrix.unitaryGroup (Fin n) ℂ, (f : Langlands.GeneralLinear n ℂ → ℂ)
        (Unitary.toUnits κ) = minorMonomial c e
          (((permUnitary σ * κ : Matrix.unitaryGroup (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) ∧
        GLPRV.IsHighestWeightVector (complexCompactAction (complexStandardLie n B))
          (fun p => ((rightWt c e p : ℤ) : ℂ)) f := by
    intro B hB
    subst hB
    exact ⟨permKMap d σ f₀, fun κ => by rw [hval, hf₀], hmap⟩
  exact key _ (by rw [hb])

end Langlands.Archimedean.LowestKType
