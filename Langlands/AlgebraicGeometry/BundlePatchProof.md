# Gluing vector bundles across a Cartier square

`Langlands.AlgebraicGeometry.BundlePatch.cartierStatement` proves
[`CartierStatement`](BundlePatch.md). For a Cartier square, restriction
of finite locally free sheaves is an equivalence with pairs of bundles
identified on the overlap. Morphisms are all compatible linear maps.
Ranks can vary. The proof uses the stated Cartier conditions with
no Noetherian hypothesis and no flatness requirement on $D\to S$.

## From sections to a bundle

Let $X$ be patching data on $U,D$ with overlap $K$. Form the
[sheaf of matching pairs](BundlePatch/Glue.md) $G(X)$ on $S$.
`Cartier.affine_open` gives affineness of $U\to S$. The map $D\to S$
is affine by hypothesis and $K\to U$ is its base change, so $K\to S$
is affine too. Hence $G(X)$ is quasicoherent.

By `Cartier.covers_localPatch` from `GroupScheme.TorsorCartier.Charts`,
each point has an affine neighborhood $V$ on which the section rings
of the two pieces form a principal patch over $\Gamma(V,\mathcal O)$.
The overlap gives their pushout by `AffinePatching.isPushout_comap`.
The [affine section tests](BundlePatch/Sections.md) give finite
projective modules on the pieces. The maps into sections on the overlap
exhibit scalar extension, including the map followed by the given
isomorphism on $K$.

Now `effective` applies [`pairs_effective`](BundlePatch/Rings.md)
to the projections from $\Gamma(V,G(X))$. This module is finite
projective, and each projection exhibits extension of scalars to
the corresponding piece. The first fact gives `glue_bundle` by
the affine cover test. For the second, the adjoint of a projection
has source the pullback of $G(X)$, whose sections also realize the
same extension of scalars. On generators its formula is exactly the
projection. It is therefore bijective on these sections and is an
isomorphism by `iso_of_adj`. The two adjoints already satisfy the
overlap condition, so together they give essential surjectivity.

## Recovering all maps

For a bundle $M$ on $S$ write $R(M)$ for its restrictions with their
canonical comparison. `unit_iso` checks $M\to G(R(M))$ on the same
affine cover. The square of section pullbacks commutes by `overlap_app`,
and all four arrows realize extension of scalars. Since $\Gamma(V,M)$
is finite projective, `pairs_of_extensions` identifies it with the
matching pairs. The unit respects both projections, hence induces
a bijection by uniqueness of the section realizing a given pair.
The affine isomorphism test proves it invertible.

Lifting a restricted map $f\colon M\to N$ to the matching sheaf
gives $f$ followed by the unit at $N$. Cancelling that isomorphism
proves faithfulness. Given any compatible pair from $R(M)$ to $R(N)$,
compose its lift with the inverse unit at $N$. The restriction of the
result has the original lift, hence is the given pair by `lift_injective`.
This proves fullness and finishes the equivalence.
