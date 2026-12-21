# Character models for the scalar and sign centres

`Langlands.Stabilization.Coefficient.evenGLCentres` proves
[`EvenGLCentresStatement`](EvenGLCentres.md). For a number field $F$ and
a positive even $n$, fix any [pinned realization](EvenGLDatum.md) $R$.
Write $d(x)=\operatorname{diag}(x,\theta(x))$ and $D(z)=d(zI_n)$.
The theorem [`evenGLDatum`](EvenGLDatumProof.md) gives ellipticity and identifies the two centres
with their Galois-fixed subgroups. Their elements are respectively all
$D(z)$ for $z\in\mathbb C^\times$ and the two matrices $1,d(-I_n)$.

## Evaluation and the matrix topology

For a cyclic additive group $M$ with generator $a$, the proof constructs
coordinates by inverting the homomorphism

$$
 \operatorname{Hom}(M,\mathbb C^\times)\longrightarrow Z,
 \qquad \chi\longmapsto D(\chi(a)).
$$

Take $a=1$ in each case. For $M=\mathbb Z$, every unit $z$ occurs by
using $m\mapsto z^m$. For $M=\mathbb Z/2\mathbb Z$, the relation $1+1=0$
gives $\chi(1)^2=1$, hence $\chi(1)=\pm1$. Both values occur by the
trivial character and the character sending $0$ to $1$ and $1$ to $-1$.
The latter maps to $d(-I_n)$. This proves surjectivity onto each specified
centre $Z$.

Since $n>0$, the first diagonal entry of the first block reads off
$\chi(a)$. Every $m\in M$ has the form $ka$ with $k\in\mathbb Z$, so
$\chi(m)=\chi(a)^k$. This gives injectivity and continuity of every
coordinate of the inverse $E$. Indeed, $\mathbb C^\times$ has the subspace
topology from $\mathbb C$, and integer powers are continuous on units.
Conversely, evaluation at $a$ followed by $D$ is continuous on the product
$(\mathbb C^\times)^M$. The scalar matrix and its inverse depend
continuously on the unit, and `Doubling.continuous_graph` handles the two
blocks. Composing with $z\mapsto (E(z)(m))_{m\in M}$ gives the inclusion
of $Z$ in the matrix group. Consequently the evaluation coordinates induce
exactly the given topology on $Z$.

## Galois action and pullback

The [global datum](Global.md) uses the identity projection on $\Gamma_F$
and the trivial cocycle of $R$. Each centre centralizes its entire
extension, so conjugation by every lift agrees with the trivial action
on its character module. The action kernels are the whole Galois group
and in particular are open. Both module coordinates are identity maps.

The pinned involution sends $zI_n$ to $z^{-1}I_n$ because transpose fixes
scalar matrices and conjugation fixes them as well. By `Doubling.graph_conj`,
block interchange thus acts by inversion on the ambient centre. Evaluating
the inverse at $m$ gives the original evaluation at $-m$, so pullback is
negation on $\mathbb Z$.

Every coinvariant relation vanishes for the trivial action. The resulting
copy of $\mathbb Z$ has zero torsion, so the two quotient isomorphisms
compose to a coordinate $u$ sending the class of $m$ to $m$. Negation
descends by linearity. In this coordinate $\theta-1$ is multiplication by
$-2$, so $(\theta-1)^2x=0$ implies $(\theta-1)x=0$ as required.

Arthur's pinned involution is given in §1.2, (1.2.1), printed p. 9.
These coordinates describe the centres in the global coefficient (3.2.4)
and their actions discussed before (3.2.6), §3.2, printed pp. 135–137.
The numerical coefficient is a [separate statement](EvenGLCoefficient.md).
The source is *The Endoscopic Classification of Representations* (2013),
`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
