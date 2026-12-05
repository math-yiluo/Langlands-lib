import Langlands.Shimura.Unitary.SimilitudeCoefficientConjugation
import Langlands.Shimura.Unitary.CohomologicalFinitePartConjugationStatement

/-!
# Complex conjugation preserves cohomological automorphic finite parts

This file proves `CohomologicalFinitePartConjugationStatement` (module
`Langlands.Shimura.Unitary.CohomologicalFinitePartConjugationStatement`): if `πf` is a
cohomological automorphic finite part in degree `i` with coefficients `ρ` through an embedding
`j : L → ℂ`, then it is one through the conjugate embedding `c ∘ j`
(`cohomologicalFinitePartConjugation`).

Given the data `(π_∞, Ψ)` for `j`, the data for `c ∘ j` are:

* the conjugate `(𝔤, K_∞)`-module `π̄_∞` on the conjugate space `V̄_∞`, with `π̄_∞(k) = π_∞(k)` and
  `π̄_∞(x) = π_∞(x̄)`, which is again an irreducible `(𝔤, K_∞)`-module (module
  `Langlands.Representation.Archimedean.GKModuleConjugation`);
* the map `Ψ̄ = c ∘ Ψ ∘ Γ⁻¹`, where `Γ = conj ⊗ c : V_∞ ⊗ (ℂ ⊗_{L,j} V) → V̄_∞ ⊗ (ℂ ⊗_{L,c∘j} V)`
  is conjugate-linear and `c` is complex conjugation of automorphic forms (module
  `Langlands.Shimura.Unitary.SimilitudeComplexConjugation`). As a composite of two
  conjugate-linear maps and a linear map, `Ψ̄` is complex linear; it is injective and satisfies
  the three intertwining conditions because `c` commutes with right translations and carries
  `R(x)` to `R(x̄)` (`conjTensorMap`, `conjTensorMap_comp_rTensor`, `conjTensorMap_comp_lTensor`).

The cohomology condition for `c ∘ j` follows from the one for `j` through the conjugate-linear
bijection `conj ⊗ c` of the tensor products with the coefficient systems
(`HarishChandraPair.nontrivial_tensorCohomology_conj`), using that complex conjugation of the
coefficient system intertwines the actions of `K_∞` and carries `dρ(x)` to `dρ(x̄)` (module
`Langlands.Shimura.Unitary.SimilitudeCoefficientConjugation`).

See `CohomologicalFinitePartConjugationProof.md`.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate
open NumberField Algebra

set_option autoImplicit false

namespace Langlands

namespace Archimedean

/-! ### Conjugating an embedding of a tensor product -/

section ConjTensorMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [AddCommGroup X] [Module ℂ X]
  {X' : Type*} [AddCommGroup X'] [Module ℂ X'] {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- **The conjugate of a linear map out of a tensor product.** For conjugate-linear bijections
`γ : X → X'` and `Λ : F → F` and a linear map `Ψ : V ⊗ X → F`, the map
`Λ ∘ Ψ ∘ (conj ⊗ γ)⁻¹ : V̄ ⊗ X' → F`, complex linear as a composite of two conjugate-linear maps
and a linear map. -/
def conjTensorMap (γ : X ≃ₛₗ[starRingEnd ℂ] X') (Λ : F ≃ₛₗ[starRingEnd ℂ] F)
    (Ψ : V ⊗[ℂ] X →ₗ[ℂ] F) : ConjSpace V ⊗[ℂ] X' →ₗ[ℂ] F :=
  Λ.toLinearMap.comp (Ψ.comp (TensorProduct.congr (ConjSpace.equiv V) γ).symm.toLinearMap)

theorem conjTensorMap_congr (γ : X ≃ₛₗ[starRingEnd ℂ] X') (Λ : F ≃ₛₗ[starRingEnd ℂ] F)
    (Ψ : V ⊗[ℂ] X →ₗ[ℂ] F) (m : V ⊗[ℂ] X) :
    conjTensorMap γ Λ Ψ (TensorProduct.congr (ConjSpace.equiv V) γ m) = Λ (Ψ m) := by
  change Λ (Ψ ((TensorProduct.congr (ConjSpace.equiv V) γ).symm
    (TensorProduct.congr (ConjSpace.equiv V) γ m))) = Λ (Ψ m)
  rw [LinearEquiv.symm_apply_apply]

/-- The conjugate of an injective map is injective. -/
theorem injective_conjTensorMap (γ : X ≃ₛₗ[starRingEnd ℂ] X') (Λ : F ≃ₛₗ[starRingEnd ℂ] F)
    {Ψ : V ⊗[ℂ] X →ₗ[ℂ] F} (hΨ : Function.Injective Ψ) :
    Function.Injective (conjTensorMap γ Λ Ψ) :=
  Λ.injective.comp (hΨ.comp (TensorProduct.congr (ConjSpace.equiv V) γ).symm.injective)

/-- **Intertwining on the first factor.** If `Ψ ∘ (a ⊗ 1) = b ∘ Ψ`, `a'` is the endomorphism of
`V̄` with `a' v̄ = conj (a v)`, and `Λ b = b' Λ`, then the conjugate map satisfies
`Ψ̄ ∘ (a' ⊗ 1) = b' ∘ Ψ̄`. -/
theorem conjTensorMap_comp_rTensor (γ : X ≃ₛₗ[starRingEnd ℂ] X') (Λ : F ≃ₛₗ[starRingEnd ℂ] F)
    {Ψ : V ⊗[ℂ] X →ₗ[ℂ] F} {a : Module.End ℂ V} {a' : Module.End ℂ (ConjSpace V)}
    {b b' : Module.End ℂ F} (ha : ∀ v, a' (ConjSpace.equiv V v) = ConjSpace.equiv V (a v))
    (hb : ∀ φ, Λ (b φ) = b' (Λ φ)) (hΨ : Ψ ∘ₗ a.rTensor X = b ∘ₗ Ψ) :
    conjTensorMap γ Λ Ψ ∘ₗ a'.rTensor X' = b' ∘ₗ conjTensorMap γ Λ Ψ := by
  set Γ := TensorProduct.congr (ConjSpace.equiv V) γ with hΓdef
  have hΓ : ∀ m, a'.rTensor X' (Γ m) = Γ (a.rTensor X m) := by
    intro m
    induction m using TensorProduct.inductionOn with
    | tmul v x =>
      rw [LinearMap.rTensor_tmul, hΓdef, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
        LinearMap.rTensor_tmul, ha]
    | add m m' hm hm' => rw [_root_.map_add, _root_.map_add, hm, hm', _root_.map_add,
        _root_.map_add]
  apply LinearMap.ext
  intro m'
  obtain ⟨m, rfl⟩ := Γ.surjective m'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hΓ, hΓdef, conjTensorMap_congr,
    conjTensorMap_congr, ← LinearMap.comp_apply Ψ, hΨ, LinearMap.comp_apply, hb]

/-- **Intertwining on the second factor.** If `Ψ ∘ (1 ⊗ g) = b ∘ Ψ`, `γ g = g' γ` and
`Λ b = b' Λ`, then the conjugate map satisfies `Ψ̄ ∘ (1 ⊗ g') = b' ∘ Ψ̄`. -/
theorem conjTensorMap_comp_lTensor (γ : X ≃ₛₗ[starRingEnd ℂ] X') (Λ : F ≃ₛₗ[starRingEnd ℂ] F)
    {Ψ : V ⊗[ℂ] X →ₗ[ℂ] F} {g : Module.End ℂ X} {g' : Module.End ℂ X'}
    {b b' : Module.End ℂ F} (hg : ∀ x, γ (g x) = g' (γ x))
    (hb : ∀ φ, Λ (b φ) = b' (Λ φ)) (hΨ : Ψ ∘ₗ g.lTensor V = b ∘ₗ Ψ) :
    conjTensorMap γ Λ Ψ ∘ₗ g'.lTensor (ConjSpace V) = b' ∘ₗ conjTensorMap γ Λ Ψ := by
  set Γ := TensorProduct.congr (ConjSpace.equiv V) γ with hΓdef
  have hΓ : ∀ m, g'.lTensor (ConjSpace V) (Γ m) = Γ (g.lTensor V m) := by
    intro m
    induction m using TensorProduct.inductionOn with
    | tmul v x =>
      rw [LinearMap.lTensor_tmul, hΓdef, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
        LinearMap.lTensor_tmul, hg]
    | add m m' hm hm' => rw [_root_.map_add, _root_.map_add, hm, hm', _root_.map_add,
        _root_.map_add]
  apply LinearMap.ext
  intro m'
  obtain ⟨m, rfl⟩ := Γ.surjective m'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hΓ, hΓdef, conjTensorMap_congr,
    conjTensorMap_congr, ← LinearMap.comp_apply Ψ, hΨ, LinearMap.comp_apply, hb]

end ConjTensorMap

end Archimedean

namespace Shimura.CentralSimpleUnitaryData

open _root_.Langlands.Archimedean

universe u v w

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Complex conjugation preserves cohomological automorphic finite parts.** If `πf` is a
cohomological automorphic finite part in degree `i` with coefficients `ρ` through `j : L → ℂ`,
then it is one through `c ∘ j`: the conjugate `(𝔤, K_∞)`-module `π̄_∞` and the map
`c ∘ Ψ ∘ (conj ⊗ c)⁻¹` witness the occurrence, and complex conjugation carries the nonzero class in
`H^i(𝔤, K_∞; π_∞ ⊗ ξ_j)` to a nonzero class in `H^i(𝔤, K_∞; π̄_∞ ⊗ ξ_{c ∘ j})`. -/
theorem cohomologicalFinitePartConjugation : D.CohomologicalFinitePartConjugationStatement C := by
  intro L _ _ j V _ _ πf W _ _ ρ i h
  obtain ⟨Vinf, _, _, ρinf, πinf, hGK, hirr, ⟨Ψ, hinj, hK, hL, hf⟩, hcoh⟩ := h
  have hσ := D.isConjugation_archimedeanPair C
  refine ⟨ConjSpace Vinf, inferInstance, inferInstance, ConjSpace.rep ρinf,
    conjLie D.complexLieConj hσ.map_lie πinf, IsGKModule.conj hσ hGK,
    IsIrreducibleGKModule.conj hσ.involutive hσ.map_lie hirr,
    ⟨conjTensorMap (coefficientConj j V) (D.automorphicConjEquiv C) Ψ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact injective_conjTensorMap _ _ hinj
  · intro k
    exact conjTensorMap_comp_rTensor _ _ (fun v => ConjSpace.rep_equiv ρinf k v)
      (fun φ => D.automorphicConj_automorphicKAction C k φ) (hK k)
  · intro x
    refine conjTensorMap_comp_rTensor _ _ (fun v => conjLie_equiv _ hσ.map_lie πinf x v)
      (fun φ => ?_) (hL (D.complexLieConj x))
    change D.automorphicConj C (D.automorphicLie C (D.complexLieConj x) φ) =
      D.automorphicLie C x (D.automorphicConj C φ)
    rw [automorphicConj_automorphicLie, complexLieConj_complexLieConj]
  · intro g
    exact conjTensorMap_comp_lTensor _ _ (fun y => coefficientConj_baseChange j (πf g) y)
      (fun φ => D.automorphicConj_automorphicFiniteAction C g φ) (hf g)
  · exact HarishChandraPair.nontrivial_tensorCohomology_conj hσ ρinf πinf (coefficientConj j W)
      (fun k y => D.coefficientConj_coefficientRepresentation j ρ
        (k : D.rationalInvolution.Points ℝ) y)
      (fun x y => D.coefficientConj_coefficientLie j ρ x y) i hcoh

end Shimura.CentralSimpleUnitaryData

end Langlands
