# Strict maximal Jacquet spectra from the norms of Jacquet profile scalars

This module derives the strict maximal Jacquet spectral test
`HasStrictKPMaximalJacquetSpectra` for a subquotient `π` of a uniform covered
cuspidal induction from an inequality on the eigenvalues of the lifted block
scalars, read through the Jacquet profiles of `π`. It is the form of Casselman's
square-integrability criterion used in the argument of Lapid and Mínguez,
Lemma A.3, to which Kaplan, Lapid and Zou, §7.1, refer for Kazhdan–Patterson
covers. There, Casselman's criterion is a positivity condition on the partial
sums of the exponents of the cuspidal blocks seen in the Jacquet module. Here it
is stated multiplicatively: the products over the initial blocks of the norms of
the block eigenvalues of the uniformizer must be below one.

## Setting

Let `σ` be a cocycle of `GL_{md}` with values in the `n`-th roots of unity, and
let `B = BlockShape.uniform m d hd` be the uniform shape with `m` blocks of size
`d > 0`. Let `I` be its root set, and let `M̃_I = kpStandardLevi σ I` be the
covered standard Levi. Let `κ`, `H`, `c` and `mB` be the data of
`coveredLeviBlockScalarPower`, so that
`coveredLeviBlockScalarPower B σ κ H c mB n p a` is the `n`-th power of the lift
of the scalar `a` in block `p`. Its image `kpUniformBlockScalarCenter` in `M̃_I`
is central. For a set `S` of blocks, `kpUniformBlockScalarProduct S a` is the
product of these central elements over `S`. Let `ϖ` be the uniformizer of `F`.

## Statements

- `kpUniformPrefixBlocks m j`: the set `{p | p < j}` of the first `j` of `m`
  blocks, with membership lemma `mem_kpUniformPrefixBlocks`.
- `projection_kpUniformBlockScalarProduct`: the projection of
  `kpUniformBlockScalarProduct S a` is the block scalar matrix of the tuple equal
  to `a ^ n` on the blocks of `S` and to `1` on the other blocks. Lean writes
  this tuple as `∏ p ∈ S, Pi.mulSingle p (a ^ n)`.
- `projection_kpUniformBlockScalarProduct_prefix`: for the first `j` blocks this
  is the diagonal matrix `torus a (n • fund (md) (jd))`. Its first `jd` diagonal
  entries are `a ^ n` and the others are `1`.
- `projection_kpLeviPrefixUniformizerPower_maximal_eq_blockScalarProduct`: if
  `i + 1 = jd`, the test element
  `kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape (md) i) 1` of the maximal
  cut `i` has the projection of `kpUniformBlockScalarProduct (kpUniformPrefixBlocks m j) ϖ`.
- `hasStrictKPMaximalJacquetSpectra_of_profileNorms`: let `τ` be an irreducible,
  quasicuspidal, genuine representation of the uniform covered Levi. Assume:
  - `coveredLeviBlockScalarPower B σ κ H c mB n p ϖ` acts on `τ` by a scalar
    `zf p` for every block `p`;
  - the pullback `A` of `τ` along `kpShapeLeviEquiv` to `M̃_I` has central
    character `χ`, and `χ` is regular (`IsKPUniformRegularCharacter`);
  - `π` is a genuine subquotient of the normalized induction of `τ`, and its
    pullback `Y` to the covered Levi of the full root set embeds by an injective
    morphism `ι` into the Levi induction of `A`;
  - for all `0 < j < m` and every block permutation `e` with
    `HasKPUniformProfile A Y e`, the product of `‖zf (e p)‖` over the first `j`
    blocks `p` is less than `1`.

  Then `π` satisfies `HasStrictKPMaximalJacquetSpectra`.

## Proof

The two matrix identities compare diagonal entries. Position `x` of block `p`
of the uniform shape is the standard coordinate `pd + x`, which is below `jd`
exactly when `p < j`. By `projection_coveredLeviBlockScalarPower`, the central
element of block `p` projects to the Levi embedding of the scalar `a ^ n` in
block `p`. This is the block scalar matrix of the tuple equal to `a ^ n` at `p`
and to `1` elsewhere. The projection of the product over `S` then follows by
induction on `S`. The
product is taken in the commutative center of `M̃_I`, and the projection is
multiplicative. The comparison with the test element is
`projection_kpLeviPrefixUniformizerPower_maximal`, which gives
`torus ϖ (n • fund (md) (i + 1))`.

For the main theorem, `hasStrictKPMaximalJacquetSpectra_of_uniformCentralAnnihilators`
(module `KPUniformMaximalStrictSpectra`) reduces the test to the following. For
every maximal cut `i` with `d ∣ i + 1`, every central element `z` of `M̃_I` with
the projection of the test element must have a strict annihilator on the uniform
Jacquet module of `π`. Write `i + 1 = jd`. Then `0 < j < m`, and `z` has the
projection of `t = kpUniformBlockScalarProduct (kpUniformPrefixBlocks m j) ϖ`.

The representation `A` is standard cuspidal by `isKPStandardCuspidal_of_shape`,
since `τ` is quasicuspidal. So `hasStrictAnnihilator_kpUniformJacquet_of_profiles`
(module `KPProfileJacquetAnnihilator`) gives the strict annihilator of `z` once,
for each Jacquet profile `e` of `Y`, the profile scalar
`kpUniformProfileScalar χ e z` has norm below one.

By `norm_kpUniformProfileScalar_of_projection_eq_prod` (module
`KPProfileScalarNorms`), the norm of that scalar is the product of `‖zf (e p)‖`
over the first `j` blocks `p`. This uses that `τ` is nontrivial, being
irreducible, and that `n ≠ 0`. The last hypothesis bounds this product by one.

## References

- Kaplan, Lapid, Zou, *Classification of irreducible representations of
  metaplectic covers of GL(r)*, Represent. Theory 27 (2023), 1041–1087, §7.1
  after Proposition 7.2 (printed p. 1082).
- Lapid, Mínguez, *On parabolic induction on inner forms of the general linear
  group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016),
  2347–2400 (manuscript arXiv:1411.6310v3), Appendix A (by Lapid, Mínguez and
  Tadić), Lemma A.3 (uniqueness of the reducibility point `s_ρ`).
