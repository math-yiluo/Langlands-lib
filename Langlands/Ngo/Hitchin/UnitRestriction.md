# Weil restriction of units

For a morphism $p:X\to Y$ and a commutative group scheme $J$ over $Y$,
`UnitRestriction p J` specifies group isomorphisms
$$
J(T) \simeq \Gamma(T\times_Y X,\mathcal O)^\times
$$
natural in every $Y$-scheme $T$. By `Gm.pointsEquiv` this is equivalent on
points to maps of $X$-schemes from $T\times_Y X$ to $\mathbb G_{m,X}$.
`gmPoints` and `gmPoints_naturality` give this form of the comparison.

`UnitRestrictionStatement` asserts that such a $J$ exists, smooth and affine
over $Y$, if $p$ is finite, flat and locally of finite presentation. The
module states this existence theorem without proving it.

Given the comparison, `UnitRestriction.baseChange` proves that it persists
after **any** base change $Y'\to Y$. For a test over $Y'$ the pullback
adjunction identifies points of the new group with points of the old group
on the underlying $Y$-test. The two test schemes on the cover agree by
pasting pullback squares. Pulling functions along this isomorphism and
taking units gives the last step. Naturality follows from naturality of the
adjunction and of `WeilRestrictionBaseChange.testNatIso`.

This is an auxiliary formulation for the linear case of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.4.1 (p. 59) and §5.1 (p. 90).
There the symmetry groupoid is described by invertible sheaves on the
spectral curve. Automorphisms of the trivial line on the pulled back curve
are exactly the displayed units. This motivates working with the full
functor on tests, including over nonreduced bases. Identifying this group
with the regular centralizer and comparing torsors with invertible sheaves
are separate assertions.
