# The quotient by the neutral centralizer in a rational twist

The modified integral in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–196, can be analyzed first
along the neutral centralizer of a semisimple part. This construction
combines the support estimate of `UniformOuterSupportProof` with the
root calculation of `HeightFiber` for the unit test.

`NeutralSlice` records a semisimple point $s$, a scheme model of its
centralizer, a topological group isomorphism from $C$ to the rational
points of the identity component, and $u\in C$. Write $j$ for the
composite into $G(F)$. The identity must lie in the closure of the
ordinary $G(F)$-conjugacy class of $j(u)$.

The slice map is $y\mapsto j(y)s$. By `schemeCentralizer` we have
$j(x)s=s\theta(j(x))$, so ordinary conjugation on $C$ becomes twisted
conjugation on the slice. The fixed subgroup of the automorphism at
$s$ is closed. Composition with the inclusion of its identity component
and passage to rational points give a closed image. Right translation
by $s$ therefore gives a closed embedding of the slice.

Suppose the group is connected reductive, the twist has finite geometric
outer order, and the local field has characteristic zero. Along the
specified general positions assume $\tau(h)\to 1$ and eventually
$\tau(h)$ centralizes $s$ in the twisted sense and
$p(h)=\tau(h)j(u)s$. Then $\tau(h)j(u)$ is eventually in the centralizer
and tends to $j(u)$. Apply `uniformOuterSupport` to the compact translate
of the compact subgroup defining the unit. The nonzero values of its
indicator occur only at conjugators mapping into one compact set in the
outer quotient, uniformly for the allowed $h$ near one.

`HeightOrbit.NeutralData` connects this slice to an orbit measure on the
ambient group. It includes the two quotient measures with their Haar
compatibility, the relative chamber heights, a unitary character, root
alignment and grouped ordinary roots, face sections and the geometric
data `RelativeRaoFace` on the selected pieces. Under the additional
hypotheses of `RelativeFiberStatement` as a general theorem and
separation for the torus, `NeutralData.chart` combines the support bound
with `HeightOrbit.fiber` at each representative in the compact set.
It gives the second chart required by `UnitDeformation.HasCharts`.
Only the support bound needs to be uniform in the representative.
