import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Basic

/-! # Splitting a lattice condition along a parabolic decomposition -/

namespace Langlands.Endoscopy.Weighted

universe s l m

/-- Let `e 𝔩`, `n` and `nBar` be independent: `e 𝔩` is disjoint from `n ⊔ nBar` and
`n` from `nBar`. Let the additive subgroup `lat` be in good position, so that every
element of `lat` is a sum of elements of `lat` lying in `e 𝔩`, in `n` and in `nBar`.
Then for `z ∈ 𝔩` and `N ∈ n`, `e z + N ∈ lat` if and only if `e z ∈ lat` and
`N ∈ lat`. -/
def LeviLatticeStatement : Prop :=
  ∀ {R : Type s} [Ring R] {𝔤 : Type l} [AddCommGroup 𝔤] [Module R 𝔤]
    {𝔩 : Type m} [AddCommGroup 𝔩] [Module R 𝔩] (e : 𝔩 →ₗ[R] 𝔤) (n nBar : Submodule R 𝔤)
    (lat : AddSubgroup 𝔤),
    Disjoint (LinearMap.range e) (n ⊔ nBar) → Disjoint n nBar →
    (∀ y ∈ lat, ∃ a ∈ lat, a ∈ LinearMap.range e ∧ ∃ b ∈ lat, b ∈ n ∧
      ∃ c ∈ lat, c ∈ nBar ∧ y = a + b + c) →
    ∀ (z : 𝔩), ∀ N ∈ n, e z + N ∈ lat ↔ e z ∈ lat ∧ N ∈ lat

end Langlands.Endoscopy.Weighted
