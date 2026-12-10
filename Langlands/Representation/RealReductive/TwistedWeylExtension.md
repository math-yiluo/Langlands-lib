# Matrix realization of the inverse-adjoint extension

Let `P` be a subgroup of `GL_n(ℂ)` invariant under `κ(g) = (g*)⁻¹`.
`liftToExtension` realizes the order-two extension in the unit group of
`M_{2n}(ℂ) × ℝ`. The map `evenIn` uses the diagonal blocks `g` and `κ(g)` with
real coordinate `1`. The element inducing `κ` swaps the two blocks and has real
coordinate `−1`. The sign ensures that the two components are distinct also when
`n = 0`. Both component maps are open embeddings, as follows from the block
projections and the separation by sign. Conjugation of an odd element with
parameter `u` by an even element with parameter `x` has parameter `x⁻¹ u κ(x)`.

For an exponential Lie algebra `W` of `P`, `isExpLieAlgebra_liftToExtension`
identifies the lifted Lie algebra with the image of `X ↦ (diag(X, −X*), 0)` on `W`.
Exponentiation of this graph gives the diagonal graph on units. Locally, positivity
of the exponential in the real coordinate forces membership in the even component.
The first block and the local inverse of the exponential recover the original Lie
coordinate. Under the graph equivalence, the adjoint of an even point acts by
ordinary conjugation, and the adjoint of an odd point with parameter `u` acts by
`X ↦ −u X* u⁻¹`.

This construction realizes the twisted component and its adjoint action that enter
the determinant in Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§4.1, printed pp. 102–103.
