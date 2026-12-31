# A smaller Levi at each rational match

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4, pp. 149–154, takes the centralizer of a split direction, transfers the Lie parameter by the inverse isogeny on rational cocharacters and counts the products of torsion and exponential factors. Here the construction takes place at a rational match \(\delta\) of a [compact family](PinnedFrameFamily.md), before imposing the hyperspecial condition. The smaller Levi is in the connected centralizer at the twist of \(\delta\). It can depend on the match. The [common system](PinnedFrameCovers.md) for all surviving twists uses the additional integral comparison.

## Construction

`seed` takes one pair over \(\delta\) and keeps its Lie representative. `exists_pointDescent` forms the actual connected centralizer at the twist of this pair. The orbit bijection puts the seed in its Lie algebra over the ground field. This gives a rational member even when the torsion class misses the unit. No assertion of quasi-splitness of that centralizer is needed.

The endoscopic torsion centralizer has split component \(z\) in the endoscopic frame torus. Write \(q\) for the map from the connected fixed torus to the endoscopic torus, \(r\) for the norm in the reverse direction and \(j\) for the fixed torus embedding at the seed. `centralizer` identifies the smaller Levi with the centralizer of \(j r z\), using the closed split image of \(r z\). By `parameter` the smaller vector is the image of \((dq)^{-1}Y\) in this Levi, its full centralizer is the embedded maximal torus and its image in the original geometric Lie algebra is exactly the seed. The inverse differential is the divided norm of [the frame logarithm](DiagramFrameLogarithm.md).

## Rational classes and multiplicity

For an ordinary rational class in the smaller stable orbit, `product` takes its chosen representative through the differentials of both inclusions, applies the geometric exponential and multiplies the torsion point at the twist. The orbit bijection and the description of the full matching family show that this is a rational diagram point.

The [class bijection by inclusion](DiagramFrameClasses.md) also gives a pair in the original family. `vector_conjugate` transports the rational conjugator between the two Lie representatives to the original group. Its inverse fixes the torsion factor and carries the original product to `product` in the twisted space convention. Here `conjugate` uses equivariance of the exponential on its domain, which contains the whole transported orbit.

`Fibre` consists of those smaller classes whose products are rationally conjugate to \(\delta\). All original pairs over \(\delta\) have the same twist. Thus injectivity and surjectivity of the Lie class bijection, together with `above_iff`, give `fibreEquiv` onto the full fibre. In particular this set is nonempty. By [the count at the original point](PinnedFrameCount.md), its cardinality times \(m=[Z_M(\delta)(F):M_\delta(F)]\) equals the rational component index at that twist. When the twist survives, the index equals the number \(h\) of surviving twists and `count` gives \(h/m\). Otherwise the restricted fibre is empty and every ambient rational conjugate misses the unit.
