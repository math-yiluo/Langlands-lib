# The weighted coefficient on a height fibre

`FibreCoefficientStatement` gives MW III.2.6(1), pp. 336–338, under the inducing model hypotheses of `TwistAxes.InducingModel`. It uses an exact sequence of full height lattices
$$
0\longrightarrow M \xrightarrow{i} \Lambda \xrightarrow{p} N\longrightarrow 0
$$
and a surjective height $h:D\to N$ with compact open kernel $K$. This describes the lattice side of the exact sequence of twist tori on p. 337. The conclusion provides a compatible splitting $e$ and the dual coordinates. The representation data include compatible Haar measures, admissibility after restriction, a common open central level, transport of the actions and inserted operators, and continuity of the ambient twisted weighted characters.

Fix a twisting point $d$ and such a model. Each compact test $f$ has a single restriction $g$ along the twisted inclusion. The ambient family $J_\chi(f)$ is zero outside a finite set of compact characters, uniformly in the torus parameter. For every $x$ with $p(x)=h(d)$, writing $m=(e x)_1$, the asserted identity is
$$
\widehat{J(g)}(m)=\mu(K)^{-1}
\sum_\chi \widetilde\chi(d)^{-1}\widehat{J_\chi(f)}(x).
$$
Here the hats denote `heightCoefficient`, with negative phase and Haar probability on the relevant torus. The left side uses the lift determined by $e$. On the right the chosen unitary extension is used at continuous characters and the family vanishes on discontinuous indices. The lattice exactness and the operator transport are hypotheses of this result.
