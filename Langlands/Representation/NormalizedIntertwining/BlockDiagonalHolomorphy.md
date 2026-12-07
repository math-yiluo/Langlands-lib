# Holomorphy of normalized intertwining operators of block-diagonal permutations

## Statement

`BlockDiagonalHolomorphyStatement` says the following. Let `B` be a block shape of `GL_N(F)`
with `m` blocks and, for every block `g` of `B`, let `S g` be a block shape of `B.size g`
(`S : BlockRefinement B`), with `m_g` blocks. For every `g` let `δ g` consist of irreducible
admissible smooth representations `δ_{g,j}` of the blocks `j` of `S g`, let
`σ g ∈ S_{m_g}` be a permutation of the blocks of `S g`, and let `u g ∈ ℂ^{m_g}`. Suppose
that for every `g` the normalized operator `N(σ g, δ g, ·)` is holomorphic at `u g`
(`IsNormalizedHolomorphicAt`). Then the normalized operator `N(τ, δ', ·)` of the
block-diagonal permutation `τ` on the flattened blocks `δ'` is holomorphic at the flattened
parameter `u'`, where these three objects are as follows.

- The flattened shape `B.flatten S` lists the inner blocks of `S 0`, then those of `S 1`, and
  so on; `B.flattenBlockEquiv S` numbers its blocks by the pairs `(g, j)` of an outer block
  `g` and an inner block `j` of `S g`, in lexicographic order. The flattened blocks
  `δ' = Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ` list the blocks
  of `δ 0`, then those of `δ 1`, and so on: the block numbered `(g, j)` is `δ_{g,j}`.
- The block-diagonal permutation `τ` sends the block numbered `(g, j)` to the block numbered
  `(g, σ g j)`. In Lean it is
  `(B.flattenBlockEquiv S).symm.trans ((Equiv.sigmaCongrRight σ).trans (B.flattenBlockEquiv S))`.
  It keeps every group of consecutive blocks coming from one outer block `g` in place, and
  permutes the blocks inside the group `g` as `σ g` does.
- The flattened parameter `u'` takes the value `u_{g,j}` at the block numbered `(g, j)`:
  `u' k = u g j` for `(g, j) = (B.flattenBlockEquiv S).symm k`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. Normalized
presentations and holomorphy are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`: `N(σ, π, ·)` is holomorphic
at `s` when some rational family presenting `N(σ, π, ·) = r(σ, π, ·)⁻¹ M(σ, π, ·)` has a
denominator that does not vanish at `s`. Holomorphy of `N(τ, δ', ·)` at `u'` is joint
holomorphy in all the coordinates of the flattened parameter.

With MW's convention `(σπ)_i = π_{σ⁻¹ i}`, the permuted datum `τδ'` lists in each group `g`
the blocks of `(σ g)(δ g)`, so `N(τ, δ', u')` maps `I(δ', u')` to the induced representation
of the flattened permuted data `(σ g)(δ g)` at the parameters `(σ g)(u g)`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: the induced representations `I(π, s) = I(π[s])`, the
  unnormalized operators `M(σ, π, s) : I(π, s) → I(σπ, σs)` for the Haar measure on `F`
  self-dual for `ψ`, the set `inv(σ) = {(i, j) : i < j, σ i > σ j}`, the factor
  `r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)
  (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))⁻¹` and the normalized operators
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`.
- The same paper, §I.6.3, proof of the Lemma, printed p. 622. For two segments, MW embed
  `J(δ, a, b)[s] × J(δ', a', b')[s']` into `δ[a + s] × ⋯ × δ[b + s] × δ'[a' + s'] × ⋯` and
  write the operator between the two long products as a product of normalized operators of
  the form `N(σ, δ[j] ⊗ δ'[j'], s)`, rank-one operators exchanging two adjacent blocks inside
  a datum of many blocks. Identifying such an operator with the two-block operator of
  `δ[j] ⊗ δ'[j']` is the compatibility stated here, for one group of two blocks and groups
  of one block. MW use it without comment.

## Remarks

- The expected argument. A pair of blocks of the flattened list in different groups `g < h`
  keeps its order under `τ`, and a pair in one group `g` is inverted by `τ` exactly when it
  is inverted by `σ g` (`GeneralLinear.BlockShape.flattenBlockEquiv_lt_iff`). So `inv(τ)` is
  the disjoint union of the sets `inv(σ g)` placed in the groups, and `r(τ, δ', u')` is the
  product of the factors `r(σ g, δ g, u g)`, each depending only on differences of
  coordinates inside one group. By induction in stages
  (`Parabolic.flattenedProductInducedEquiv` identifies `I(δ')` with the outer product of the
  inner inductions), the integral defining `M(τ, δ', ·)` runs over a unipotent group inside
  the Levi subgroup of `B`, and `M(τ, δ', ·)` is induced from the tensor product of the
  `M(σ g, δ g, ·)`. Hence `N(τ, δ', ·)` is induced from the tensor product of the
  `N(σ g, δ g, ·)`, and a tensor product of presentations regular at the points `u g`
  presents it with a denominator that does not vanish at `u'`.
- The complementary case, a permutation moving the lists of inner blocks of whole outer blocks
  and keeping the order inside each list, is `refinedPermutation` in the module
  `Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint`, whose
  statement `RefinedIntertwiningAtPointStatement` compares its operator with the operator of
  the outer blocks. MW's §I.1 (1), `N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)`, relates the
  operators of composed permutations.
- The normalizing factors are built from the Library's pair factors `IsBlockPairLPolynomial`
  and `IsBlockPairEpsilonFactor` (module
  `Langlands.Representation.NormalizedIntertwining.NormalizingFactor`), which are those of
  irreducible representations, through Langlands data; the blocks are assumed irreducible and
  admissible, as in `TemperedHolomorphyStatement` and `RefinementHolomorphyStatement`.
- MW work over any local field; here `F` is a `p`-adic field. Only holomorphy is stated, not
  the identification of the values of `N(τ, δ', u')` with the induced values of the
  `N(σ g, δ g, u g)`.
- This module states the property and does not prove it.
