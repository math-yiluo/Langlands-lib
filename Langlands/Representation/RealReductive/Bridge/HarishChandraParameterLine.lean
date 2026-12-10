import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Harish-Chandra parameters along an affine line

Let `𝔥` be a split Cartan subalgebra of a finite-dimensional complex Lie algebra `𝔤`. The
half-sum `ρ_X` of the roots with positive real part at `X ∈ 𝔥` does not depend on the weight basis
used to write it. Consequently an infinitesimal character `χ` with Harish-Chandra parameter `Λ`
is computed by any fixed weight basis and any fixed real-regular element: a central `z` is
congruent to `χ(z)` modulo the mirror Verma right ideal `R_X(Λ + ρ_X)`. Along an affine line
`Λ₀ + s Λ₁` of parameters, the value `χ(z)` of a central element is therefore a polynomial
function of `s`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra Langlands.Algebra.UniversalEnveloping Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The half-sum of the roots with positive real part at `X` does not depend on the weight
basis: each root is the weight of exactly one vector of either basis. -/
theorem WeightBasis.rho_eq_rho (B B' : WeightBasis H) (X : H) : B.rho X = B'.rho X := by
  classical
  have hB' : ∀ a, ∃ a', ⇑(B'.w a') = ⇑(B.w a) := fun a =>
    B'.exists_index (B.weightSpace_ne_bot a)
  choose f hf using hB'
  have hval : ∀ a, B.w a X = B'.w (f a) X := fun a => (congrFun (hf a) X).symm
  unfold WeightBasis.rho
  congr 1
  refine Finset.sum_nbij f ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_univ, true_and, Finset.mem_filter] at ha ⊢
    rwa [← hval]
  · intro a₁ h₁ a₂ h₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    have heq' : f a₁ = f a₂ := heq
    have h : ⇑(B.w a₁) = ⇑(B.w a₂) := (hf a₁).symm.trans (heq' ▸ hf a₂)
    exact B.line' a₁ a₂ (B.ne_zero_of_re_ne_zero (ne_of_gt h₁)) h
  · intro a' ha'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha'
    obtain ⟨a, ha⟩ := B.exists_index (B'.weightSpace_ne_bot a')
    have hre : 0 < (B.w a X).re := by
      rw [show B.w a X = (⇑(B.w a)) X from rfl, ha]
      exact ha'
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hre
    · refine B'.line' (f a) a' ?_ ((hf a).trans ha)
      rw [hf a]
      exact B.ne_zero_of_re_ne_zero (ne_of_gt hre)
  · intro a _
    exact LinearMap.coe_injective (hf a).symm

variable [FiniteDimensional ℂ L]

/-- An infinitesimal character with Harish-Chandra parameter `Λ` is computed by any weight basis
and any real-regular element. -/
theorem IsHarishChandraParameter.sub_mem_vermaIdeal (hC : IsSplitCartan H)
    {Λ : H →ₗ[ℂ] ℂ} {χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ}
    (h : IsHarishChandraParameter H Λ χ) (B₀ : WeightBasis H) {X₀ : H}
    (hX₀ : IsRealRegular H X₀) (z : Subalgebra.center ℂ U) :
    (z : U) - algebraMap ℂ U (χ z) ∈ vermaIdeal H X₀ (Λ + B₀.rho X₀) := by
  obtain ⟨B, X, hX, hz⟩ := h
  have h₁ := hz z
  rw [WeightBasis.rho_eq_rho B B₀ X] at h₁
  exact B₀.sub_mem_vermaIdeal_rho hC hX hX₀ Λ z.2 h₁

/-- Two infinitesimal characters with the same Harish-Chandra parameter are equal. -/
theorem IsHarishChandraParameter.unique (hC : IsSplitCartan H) {Λ : H →ₗ[ℂ] ℂ}
    {χ χ' : Subalgebra.center ℂ U →ₐ[ℂ] ℂ} (h : IsHarishChandraParameter H Λ χ)
    (h' : IsHarishChandraParameter H Λ χ') : χ = χ' := by
  obtain ⟨B₀, X₀, hX₀, -⟩ := id h
  refine AlgHom.ext fun z => ?_
  exact eq_of_sub_mem_vermaIdeal hC hX₀ _ _ (h.sub_mem_vermaIdeal hC B₀ hX₀ z)
    (h'.sub_mem_vermaIdeal hC B₀ hX₀ z)

/-- **Central characters along a line of parameters.** For a central element `z` there is a
polynomial `p` such that every infinitesimal character with Harish-Chandra parameter
`Λ₀ + s Λ₁` takes the value `p(s)` at `z`. -/
theorem exists_polynomial_isHarishChandraParameter (hC : IsSplitCartan H) (B₀ : WeightBasis H)
    {X₀ : H} (hX₀ : IsRealRegular H X₀) (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (z : Subalgebra.center ℂ U) :
    ∃ p : ℂ[X], ∀ (s : ℂ) (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ),
      IsHarishChandraParameter H (Λ₀ + s • Λ₁) χ → χ z = p.eval s := by
  obtain ⟨p, hp⟩ := exists_polynomial_sub_mem_vermaIdeal hC hX₀ (z : U)
    (fun h => commutatorMap_eq_zero_of_mem_center z.2 (h : L)) (Λ₀ + B₀.rho X₀) Λ₁
  refine ⟨p, fun s χ hχ => ?_⟩
  have h₁ := hχ.sub_mem_vermaIdeal hC B₀ hX₀ z
  rw [show Λ₀ + s • Λ₁ + B₀.rho X₀ = Λ₀ + B₀.rho X₀ + s • Λ₁ by abel] at h₁
  exact eq_of_sub_mem_vermaIdeal hC hX₀ _ _ h₁ (hp s)

end Langlands.RealReductive
