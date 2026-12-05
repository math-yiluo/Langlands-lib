# Local freeness of bounded holomorphic functions

`normalCrossingsLocallyFreeBoundedFunctions` proves
`NormalCrossingsLocallyFreeBoundedFunctionsStatement`. For a finite covering of the
complex points of a strict normal crossings complement, every point of the ambient
scheme has an analytic neighbourhood where the bounded holomorphic functions on the
covering have a finite basis. The basis works over every open subset of that
neighbourhood, with coefficients holomorphic on the subset.

This is the local calculation in SGA 1, Exposé XII, proof of Théorème 5.1, step c)
(printed p. 253, [arXiv:math/0206203v2](https://arxiv.org/abs/math/0206203v2)).

At an ambient complex point, `nonempty_normalCrossingsChart` gives a chart onto a
polydisc. The open immersion embeds the complex points of the complement into the ambient
complex points. The chart identifies the part of that image in its source with the
polydisc minus the boundary coordinate hyperplanes. Restrict the given covering to that
part of its base and use this homeomorphism to obtain a covering of the punctured
polydisc. Its fibres inject into the corresponding fibres of the given covering.

Apply `exists_bounded_covering_basis` and extend each basis function by zero outside the
preimage of the chart source. That preimage is open, so the extension has the same germs
there. The chart's analytic dictionary on the complement identifies the two holomorphy
conditions. Local bounds transfer along the inverse chart, including at the base points
on the removed hyperplanes.

Each open subset of the chart source maps to an open subset of the polydisc. The
polydisc expansion on that subset gives the scheme coefficients by composition with the
chart, using its analytic dictionary on the ambient scheme. In the converse direction,
composing the scheme coefficients with the inverse chart gives holomorphic coefficients
on the polydisc, which vanish by uniqueness there whenever the combination vanishes on
the covering.
