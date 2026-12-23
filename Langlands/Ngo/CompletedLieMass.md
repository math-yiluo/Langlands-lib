# Local Lie mass from the completed affine Springer presentation

`CompletedLieMassStatement` is an internal reduction of the mass calculation in Ngô §§8.2.4–5 to a presentation over the completed maximal unramified field. It concerns a nonarchimedean local field $k$, a `ReductiveLieOrbit` with torus centralizer $J$ and a model $\mathcal J$ of $J$. The ambient group model and $\mathcal J$ are smooth with connected special fibres. The Galois coefficient field of the orbit may be chosen independently of the separable closure used to construct the completion $L$. A lift of geometric Frobenius induces $\rho$ on $L$ preserving its valuation ring.

Use $H=G(L)$ in coefficient coordinates, $\sigma$ induced by $\rho$, the completed integral subgroup $U$ and the extended Lie point $y$. The hypotheses on a set $V$ of completed Lie points are stability under $U$ and agreement on extended rational points with the original integral Lie lattice. The geometric presentation is a set $M$ with an action of the local Picard quotient, compatible Frobenius $\tau$ and a bijection to the locus of $gU$ with $g^{-1}y\in V$. This bijection carries $\tau$ to $gU\mapsto\sigma(g)U$ and the Picard action to left translation via the given centralizer coordinates. Assume the twisted groupoid has finitely many isomorphism classes.

Then this groupoid is finite in the sense of `GroupoidCardinality.IsFinite`. For any Haar measure $dt$ on $J(k)$ its stable cardinality equals
$$
\operatorname{vol}_{dt}(\mathcal J(\mathcal O_k))\,\mathrm{SO}(d,dt).
$$
The orbital integral uses ambient integral subgroup volume one. The same formula holds for weighted cardinality with `kappaLieIntegral` in place of the stable integral if the following further inputs hold.

* An isomorphism $e$ from torus first cohomology to torsion in the Picard twist coinvariants satisfies `Counting.AgreesOnTransporters` for the chosen Galois field and the completed field.
* The Picard character $\omega$ is Frobenius invariant. Its value at $a$ equals the value of the orbital character $\chi$ at $z$ whenever $e(z)$ is the twist class of $a$.

The weight is evaluated on the twist of the object, with the same automorphism denominators as in the stable cardinality. The statement leaves the construction of the lattice and the geometric presentation open.
