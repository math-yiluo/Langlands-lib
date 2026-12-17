# Equivariance of the dual torus inclusion up to conjugation

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.6.4, p. 16,
compares two actions on the complex dual torus of a regular centralizer.
`DualTorusConjugacyStatement` formulates the comparison for every maximal
$F$-torus $T$ in a connected reductive group $G$, using a separable closure
$K/F$. The fields are in `Type` as in the construction of the pinned
complex dual group. This comparison is geometric and uses no valuation.

Use the [pinning over $K$](PinnedDuality.md) with the specified maximal
torus. Write $D$ for its [based root datum](PinnedCentre.md), $s$ for the
star action on $D$ and $\rho$ for the geometric action on $X_*(T_K)$.
The map $\iota$ is `Ngo.dualSection D`, the inclusion of dual torus
points into the complex group. For each $\sigma\in\operatorname{Gal}(K/F)$
the statement asks for a single $g\in\widehat G(\mathbf C)$ such that
for every $t\in\widehat T(\mathbf C)$,

$$
  s(\sigma)\bigl(\iota(t)\bigr)
   = g\,\iota\bigl(t\circ\rho(\sigma^{-1})\bigr)\,g^{-1}.
$$

Here the left action on group points is
[`Ngo.dualPointAction`](../../Ngo/Endoscopy/Pinned.md). The inverse on
the right comes from the action on characters of the cocharacter lattice.
In cameral coordinates $\rho$ is the cocharacter action described in
[CameralCharacter](CameralCharacter.md).

The uniformity in $t$ comes from the Weyl correction relating the ordinary
Galois action to the star action, expressed by
`GaloisPinningData.exists_weyl_mul_galoisAction_eq_starAction`. A representative
of this correction in the [dual normalizer](../../Ngo/Endoscopy/Normalizer.md)
acts by conjugation on the whole torus. No compatibility among the choices
of representatives for different $\sigma$ is asserted. On central points
conjugation has no effect, which explains the fixed-centre inclusion used
in §1.6.4. This file states the comparison.
