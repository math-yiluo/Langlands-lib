import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearMap

/-! # Invariant bilinear forms, fixed vectors and the augmentation submodule

For a group `G` acting linearly on a vector space `M` over a field `K`, write
`V = ⨅ g, ker (ρ g - 1)` for the fixed vectors and `I = ⨆ g, range (ρ g - 1)` for the
augmentation submodule. For every bilinear form `β` on `M` invariant under `G`, the vectors of
`I` are orthogonal on the left to the fixed vectors: `β ((ρ g - 1) x) y = β (ρ g x) (ρ g y) - β x y`
vanishes when `ρ g y = y`. Consequently `V ⊓ I` lies in the left kernel of the restriction of
`β` to `V`, and by rank–nullity
`dim (V ⊓ I) + rank (β|V) ≤ dim V` (`finrank_fixed_inf_augmentation_add_finrank_range_le`).
No nondegeneracy of `β` is needed. If moreover a surjection `π : V → E` kills the left kernel
of `β|V`, then `dim (V ⊓ I) + dim E ≤ dim V`
(`finrank_fixed_inf_augmentation_add_finrank_le_of_surjective`).
-/

namespace Langlands.LinearAlgebra

variable {K M G : Type*} [Field K] [AddCommGroup M] [Module K M] [Group G]

/-- The fixed vectors of a linear group action. -/
abbrev actionFixedSubmodule (ρ : G →* (M ≃ₗ[K] M)) : Submodule K M :=
  ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)

/-- The augmentation submodule of a linear group action, spanned by the vectors
`ρ g x - x`. -/
abbrev actionAugmentationSubmodule (ρ : G →* (M ≃ₗ[K] M)) : Submodule K M :=
  ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)

/-- A vector of the augmentation submodule pairs to zero, on the left, with every fixed
vector under an invariant bilinear form. -/
theorem invariantForm_augmentation_fixed_eq_zero (ρ : G →* (M ≃ₗ[K] M))
    (β : M →ₗ[K] M →ₗ[K] K) (hβ : ∀ g x y, β (ρ g x) (ρ g y) = β x y)
    {z : M} (hz : z ∈ actionAugmentationSubmodule ρ) {y : M} (hy : y ∈ actionFixedSubmodule ρ) :
    β z y = 0 := by
  have hfix : ∀ g, ρ g y = y := fun g => by
    have h := (Submodule.mem_iInf _).1 hy g
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
    exact h
  refine Submodule.iSup_induction _ (motive := fun z => β z y = 0) hz ?_ ?_ ?_
  · intro g z hz
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hz
    change β (ρ g x - x) y = 0
    rw [map_sub, LinearMap.sub_apply]
    conv_lhs => arg 1; rw [← hfix g]
    rw [hβ, sub_self]
  · simp
  · intro z w hz hw
    rw [map_add, LinearMap.add_apply, hz, hw, add_zero]

/-- **Rank bound.** For an invariant bilinear form `β` on a finite-dimensional
representation, the dimension of the intersection of the fixed vectors `V` with the
augmentation submodule, plus the rank of the restriction of `β` to `V`, is at most `dim V`. -/
theorem finrank_fixed_inf_augmentation_add_finrank_range_le [FiniteDimensional K M]
    (ρ : G →* (M ≃ₗ[K] M)) (β : M →ₗ[K] M →ₗ[K] K)
    (hβ : ∀ g x y, β (ρ g x) (ρ g y) = β x y) :
    Module.finrank K (actionFixedSubmodule ρ ⊓ actionAugmentationSubmodule ρ : Submodule K M) +
        Module.finrank K (LinearMap.range
          (β.compl₁₂ (actionFixedSubmodule ρ).subtype (actionFixedSubmodule ρ).subtype)) ≤
      Module.finrank K (actionFixedSubmodule ρ) := by
  set V := actionFixedSubmodule ρ
  set βV := β.compl₁₂ V.subtype V.subtype
  have hker : ∀ z : (V ⊓ actionAugmentationSubmodule ρ : Submodule K M),
      Submodule.inclusion inf_le_left z ∈ LinearMap.ker βV := fun z => by
    rw [LinearMap.mem_ker]
    ext y
    exact invariantForm_augmentation_fixed_eq_zero ρ β hβ z.2.2 y.2
  let f : (V ⊓ actionAugmentationSubmodule ρ : Submodule K M) →ₗ[K] LinearMap.ker βV :=
    LinearMap.codRestrict (LinearMap.ker βV) (Submodule.inclusion inf_le_left) hker
  have hf : Function.Injective f := fun z w hzw => by
    apply Submodule.inclusion_injective (inf_le_left : V ⊓ actionAugmentationSubmodule ρ ≤ V)
    exact congrArg Subtype.val hzw
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_range_add_finrank_ker βV
  omega

/-- **Rank bound through a quotient.** Let `β` be an invariant bilinear form on a
finite-dimensional representation with fixed vectors `V` and augmentation submodule `I`, and
let `π : V → E` be a surjective linear map vanishing on every vector of `V` that is
orthogonal on the left to all of `V`. Then `dim (V ⊓ I) + dim E ≤ dim V`. -/
theorem finrank_fixed_inf_augmentation_add_finrank_le_of_surjective [FiniteDimensional K M]
    {E : Type*} [AddCommGroup E] [Module K E]
    (ρ : G →* (M ≃ₗ[K] M)) (β : M →ₗ[K] M →ₗ[K] K)
    (hβ : ∀ g x y, β (ρ g x) (ρ g y) = β x y)
    (π : actionFixedSubmodule ρ →ₗ[K] E) (hπ : Function.Surjective π)
    (hrad : ∀ v : actionFixedSubmodule ρ,
      (∀ w : actionFixedSubmodule ρ, β v w = 0) → π v = 0) :
    Module.finrank K (actionFixedSubmodule ρ ⊓ actionAugmentationSubmodule ρ : Submodule K M) +
        Module.finrank K E ≤
      Module.finrank K (actionFixedSubmodule ρ) := by
  have hker : ∀ z : (actionFixedSubmodule ρ ⊓ actionAugmentationSubmodule ρ : Submodule K M),
      Submodule.inclusion inf_le_left z ∈ LinearMap.ker π := fun z => by
    rw [LinearMap.mem_ker]
    exact hrad (Submodule.inclusion inf_le_left z) fun w =>
      invariantForm_augmentation_fixed_eq_zero ρ β hβ z.2.2 w.2
  let f : (actionFixedSubmodule ρ ⊓ actionAugmentationSubmodule ρ : Submodule K M) →ₗ[K]
      LinearMap.ker π :=
    LinearMap.codRestrict (LinearMap.ker π) (Submodule.inclusion inf_le_left) hker
  have hf : Function.Injective f := fun z w hzw => by
    apply Submodule.inclusion_injective
      (inf_le_left : actionFixedSubmodule ρ ⊓ actionAugmentationSubmodule ρ ≤ _)
    exact congrArg Subtype.val hzw
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h2
  omega

end Langlands.LinearAlgebra
