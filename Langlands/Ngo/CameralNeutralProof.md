# The open comparison and its effect on identity components

`Langlands.Ngo.cameralNeutral` proves `CameralNeutralStatement` by applying
`cameralNeutral_of` to `cameralComparison`, `cameralRootOpen` and
`cameralFactorization`. The auxiliary theorem deduces the result from
`CameralComparisonStatement`, `CameralRootOpenStatement` and
`CameralFactorizationStatement`. These are the split versions of
Proposition 2.4.2, Lemma 2.4.6 and Proposition 2.4.7 in Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS 111 (2010), pp. 33–37. The conclusion on components is
Corollary 2.4.8 on p. 37. The Lean formulation works over a field satisfying
`GoodCharacteristic`, including characteristic zero, with the given split
pinning, adjoint action, characteristic map and Kostant section.

Choose the normalized comparison $j$ on affine tests and its factorization
through an isomorphism $e$ onto the root subfunctor. Splitting the pinned
torus identifies both its character and cocharacter lattices with
$\mathbf Z^I$ for a finite set $I$. This supplies the finite free modules
needed to represent the root subfunctor by an open subgroup of the given
fixed model $M$. Reducedness comes from the pinning.

The Lie vector scheme is separated, so
`ActionStabilizer.isAffineHom_stabilizerGroup` gives an affine stabilizer
morphism. Pullback along the section preserves affineness. Since the toral
quotient is affine, the regular centralizer $J$ is affine as well.
`Cameral.realize` now gives a homomorphism $f:J\to M$ representing $j$.
`Cameral.represents_realize` and `Cameral.Represents.unique` verify the
point formula and uniqueness for this $j$.

By `Cameral.Represents.open_of_factor`, the equality of the composite of
$e$ with the inclusion and $j$ identifies $f$ with an isomorphism followed
by the open immersion. The group of $M$ is smooth. Hence
`Cameral.identifiesNeutral_of_open` applies to $f$. Given representatives
$i:C\to J$ and $l:D\to M$ of the relative identity components, $f\circ i$
also represents the identity component of $M$. Uniqueness gives an
isomorphism $d:C\to D$ satisfying $l\circ d=f\circ i$.
