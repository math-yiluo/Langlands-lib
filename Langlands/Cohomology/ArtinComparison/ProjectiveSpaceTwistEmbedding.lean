import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic

/-! # Embedding a module on projective space into copies of a twist -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.RelativeSerreVanishing Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

/-- For every scheme `S`, every `n k : ℕ` and every module `F` on `ℙⁿ_S`, there is a
monomorphism from `F` into a finite direct sum of copies of the twist `F(k) = F ⊗ 𝒪(k)`. With
the homogeneous coordinates `x₀, …, xₙ`, the map `F → F(k)ⁿ⁺¹` with components
`f ↦ f ⊗ xᵢᵏ` is one: on `D₊(xᵢ)` the section `xᵢᵏ` trivializes `𝒪(k)`, so the `i`-th
component is an isomorphism there. -/
def ProjectiveSpaceTwistEmbeddingStatement : Prop :=
  ∀ (S : Scheme.{u}) (n k : ℕ) (F : (projectiveSpaceOver n S).Modules),
    ∃ (N : ℕ) (b : Bicone (C := (projectiveSpaceOver n S).Modules)
        fun _ : Fin N => (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F)
      (_ : b.IsBilimit), ∃ ι : F ⟶ b.pt, Mono ι

end Langlands.Cohomology.ArtinComparison
