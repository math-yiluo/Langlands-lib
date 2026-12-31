# Neighborhoods from twisted rotation charts

For a plane chart $j$ and its complexification $J$, let $r$ denote the real mirror and write $j(v)$ for the rotation of parameters $v$. The set `twistedChartSaturation J W` in the determinant minus one coset consists of elements special orthogonally conjugate to some $j(v)r$ with $v\in W$.

`twistedChartSaturation_mem_nhds` gives a neighborhood of $b=j(u)r$ inside this set when $W$ is a neighborhood of $u$ and $u$ satisfies `squareSimpleCoordinates`. It uses a rotation model with continuous isomorphism and inverse, a preconnected compact Cartan with positive system, and a frame with real linearly independent forms. The chart must realize the model's Cartan rotations in the specified order. The proof uses the norm-one group, which can have more than one component.

## Argument

The embedding $\iota$ of the norm-one group has image the special orthogonal group. Every determinant minus one element $x$ has square in that image. For each $g$ in the image, $b^{-1}gxg^{-1}$ belongs to it as well. These determinant computations verify the component conditions of `eventually_mem_cartanCosetSaturation`.

Write $v(t)$ for the tuple of a Cartan element $t$ in the chart's order. Conjugating $\iota(t)$ by $b^{-1}$ reflects $v(t)$ in the distinguished coordinate. The reflected tuple lifts back to the Cartan by `exists_normOneInclusion_rotate`. Also $b^2$ comes from a regular Cartan element by `exists_regular_twistedSquare`.

The continuous map $t\mapsto u\,\theta(v(t))$ sends the identity to $u$. Take the preimage of $W$ as the Cartan neighborhood in the local conjugation theorem. Every sufficiently close element in the coset is then conjugate to $b\iota(t)=j(u\,\theta(v(t)))r$ with the indicated tuple in $W$.
