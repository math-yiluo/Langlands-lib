# The infinitesimal character decomposition of elliptic traces

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 428–429, form spaces of elliptic characters and their parts with a prescribed infinitesimal parameter. IV.3.4, pp. 461 and 463, uses this distinction on the elliptic coordinates of each Levi. `EllipticCharacterBlocksStatement` works in inner type with actual linear functionals on the smooth compactly supported twisted tests, for a fixed Haar measure.

Choose a parabolic pair, a Lie algebra automorphism, and a set $S$ of normalizer lifts. Use all `EllipticRealization` models of those lifts for these data. Taking $S$ to be the whole set of lifts includes every such model. Taking it to consist of lifts trivial on the fixed split subgroup restricts to the normalized parameters. `EllipticTrace.Realizes` means that the functional gives the twisted trace of the model in every orbit chart. Each model has a unique such distribution character.

`EllipticTrace.space` is the algebraic span of these traces. `EllipticTrace.block` at $\chi$ uses those with common ordinary infinitesimal character $\chi$ on all simple subquotients. These blocks sum directly to the space. For every element $\Theta$ of the $\chi$ block and every twisted test $f$, the central action satisfies
$$
  \Theta(D(z)f)=\chi(z)\Theta(f).
$$
For any finite collection of blocks and any prescribed complex multipliers there is one central element $z$ giving all of them. In particular one can select a subset of a finite collection by multipliers zero and one. The assertion prescribes no values on the remaining blocks. It concerns the span of the given realizations and does not assume linear independence within one block.
