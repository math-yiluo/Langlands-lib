# Embedding a module on projective space into copies of a twist

Let `S` be a scheme, `n : ℕ`, and `ℙⁿ_S = projectiveSpaceOver n S` with twisting sheaf
`𝒪(1) = projectiveSpaceTwistingSheaf n S`. For a module `F` on `ℙⁿ_S` and `k : ℕ`, write
`F(k)` for `(twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F`, the tensor product of
`F` with the `k`-th tensor power of `𝒪(1)`.

`ProjectiveSpaceTwistEmbeddingStatement` asserts that for every scheme `S`, all `n k : ℕ` and
every module `F` on `ℙⁿ_S`, there are `N : ℕ`, a bilimit bicone `b` in `(ℙⁿ_S).Modules` on `N`
copies of `F(k)` (a direct sum `F(k)^N`) and a monomorphism `ι : F ⟶ b.pt`. No finiteness or
quasi-coherence is assumed of `F`. This file states the assertion and does not prove it.

## Mathematical origin

Let `x₀, …, xₙ` be the homogeneous coordinates, global sections of `𝒪(1)`, so that `xᵢᵏ` is a
global section of `𝒪(k)`. Multiplication by `xᵢᵏ` is a morphism `F ≅ F ⊗ 𝒪 ⟶ F ⊗ 𝒪(k) = F(k)`.
On the standard open `D₊(xᵢ)` the section `xᵢᵏ` generates `𝒪(k)`, so this morphism is an
isomorphism there. Take `N = n + 1` and let `ι` have the `i`-th component multiplication by
`xᵢᵏ`. The kernel of `ι` restricts to zero on each `D₊(xᵢ)`, because the `i`-th component is
injective there. These opens cover `ℙⁿ_S`, so the kernel is zero and `ι` is a monomorphism.

The statement serves the reduction of degree-zero relative GAGA for the projection
`ℙⁿ_Y ⟶ Y` (`ProjectiveSpaceModuleDirectImageComparisonStatement`). Embedding a coherent module
into copies of a high twist, where the comparison is already known to be invertible, gives
injectivity of the comparison at the module itself.

## Sources

The statement is an auxiliary lemma derived above; it has no single literature locator.
