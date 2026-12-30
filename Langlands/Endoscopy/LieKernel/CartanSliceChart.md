# A transverse volume comparison for Cartan saturations

`CartanSaturation.SliceChartStatement` asserts the `SliceChart` hypothesis of
[`CartanSaturation.NilpotentDescentStatement`](CartanSaturationNilpotent.md)
for every finite dimensional Lie algebra $L$ over a characteristic-zero
nonarchimedean local field $F$, every subspace $T$ and every additive Haar
measure $\mu$ on $L$. The topology is the module topology, with its Borel
measurable space.

Write $\operatorname{sat}(S)$ for the union of images of $S\subseteq L$
under the $F$-linear Lie automorphisms fixing the centre pointwise. For
$z\in L$, choose a complement $W$ to $[z,L]$ and additive Haar measure
$\sigma$ on $W$. Every neighbourhood of zero in $W$ contains a compact open
neighbourhood $V$ with the following property for some fixed $c>0$. For
every compact $D\subseteq V$ there is a compact
$K\subseteq\operatorname{sat}(z+D)$ such that

$$
\mu(K\cap\operatorname{sat}(B))=
 c\,\sigma\{w\in D\mid z+w\in\operatorname{sat}(B)\}
$$

for every regular parameter set $B$ in $T$, viewed in $L$. As in `Regular`,
$B$ is open in $T$, the adjoint kernel equals $T$ throughout $B$, and the
half-discriminant has one positive value there. The measures in this identity
are outer measures. If $D$ is a neighbourhood of zero then $K$ must be a
neighbourhood of $z$.

The internal statement isolates the volume comparison used in nilpotent
descent. Its motivation is that the tangent vectors from inner derivations
span $[z,L]$, so that the local change of variables for an invertible strict
derivative applies in complementary orbit and slice directions. It requires
no semisimplicity or nilpotence hypothesis. This file states the comparison.
