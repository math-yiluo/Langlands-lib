# The central character on coefficient points

Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
p. 292, uses the character of the center induced by the half-sum of positive
roots in (3). In characteristic zero we need it on geometric points, invariant
under the Galois action and compatible with extension of the coefficient field
as in property (4).

For a group $C$ over $F$ and field extension $\Omega/F$, `GeometricRho`
requires the group over $\Omega$ to be affine and to admit a split pinning
for which the character satisfies `IsRhoSign`. The character is given on the
center of $C(\Omega)$. It is pulled back to the center of the section group of
$C_\Omega$ along `baseChangeCoeffEquiv` to apply that condition.

`GeometricRhoStatement` asserts that for simply connected $C$ and algebraically
closed $\Omega$ of characteristic zero there is a unique such character $\chi$,
and that it is invariant under all $F$-automorphisms of $\Omega$. More generally,
let $M$ have characteristic zero with field maps from $K$ and $F$, let
$j\colon\Omega\to M$ be an $F$-embedding, and let $D$ over $K$ carry a
character on the center of $D(M)$ satisfying `GeometricRho`. For an isomorphism
$C_M\simeq D_M$, if the extension of a central point of $C(\Omega)$ goes to
a central point of $D(M)$, their signs agree. The target character and the
centrality of the target point are given. The assertion combines the comparison
of pinned characters with scalar extension in a tower of fields.
