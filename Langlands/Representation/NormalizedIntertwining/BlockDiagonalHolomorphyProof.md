# Proof of `BlockDiagonalHolomorphyStatement`

`blockDiagonalHolomorphy` proves `BlockDiagonalHolomorphyStatement` (module
`BlockDiagonalHolomorphy`). Let `F` be a p-adic field (`PadicField`), with one fixed unitary
additive character `ψ` and its self-dual Haar measure `ν`; every normalized operator below,
inner or flattened, is normalized with this same pair `ψ, ν`. For irreducible admissible
blocks `δ g` of the inner shapes `S g` of a block shape `B`, permutations `σ g` and inner
parameters `u g`, if every normalized operator `N(σ g, δ g, ·)` of Mœglin–Waldspurger (§I.1,
printed p. 607, which treats every local field; here only the p-adic case) is holomorphic at
`u g`, then the normalized operator of the block-diagonal permutation of the flattened blocks
is holomorphic at the flattened parameter. This is induction in stages for normalized operators,
which Mœglin–Waldspurger use without comment, for instance in the proof of the Lemma of §I.6.3
(printed p. 622).

## Proof

Choose for every `g` a normalized presentation `Q g` of `N(σ g, δ g, ·)` regular at `u g`. The
family in stages `stagesFamily Q` (module `BlockDiagonalFamily`) is a rational family for the
block-diagonal permutation over the flattened parameters. Its numerator at a parameter induces
the inner numerators at the inner parameters and identifies the result through induction in
stages; its denominator is the product of the inner denominators.

- It is a normalized presentation (`isNormalizedPresentation_stagesFamily`, module
  `BlockDiagonalNormalization`). The normalizing factor of the block-diagonal permutation is
  the product of the inner normalizing factors, because its inversions are the inner
  inversions. On the convergence chamber the intertwining integral of the block-diagonal
  permutation is induced in stages from the inner integrals (module `BlockDiagonalTransport`).
  The cleared relation found there extends to all parameters by the identity theorem for
  rational families.
- It is regular at the flattened parameter (`stagesFamily_isRegularAt`), since its
  denominator there is `∏ g, (Q g).denAt (u g) ≠ 0`.

The block-diagonal permutation and the flattened parameter of the statement are
definitionally `blockDiagonalPermutation B S σ` and `flatParameter B S u`.

## Supporting modules

`CompactChartRange`, `BlockDiagonalStages`, `BlockDiagonalGeometry`,
`BlockDiagonalMatrices`, `BlockDiagonalIntegral`, `BlockDiagonalTransport`,
`BlockDiagonalFlat`, `BlockDiagonalCharts`, `BlockDiagonalFamily` and
`BlockDiagonalNormalization`, each described in its own Markdown page.
