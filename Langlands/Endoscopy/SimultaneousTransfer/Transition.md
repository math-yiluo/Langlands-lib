# Changing the auxiliary extension

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.5 pp. 35–39 and I.2.6 pp. 39–40
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use a function on the fiber product of two auxiliary spaces to identify
their test functions. The chart of the second base may incorporate an
isomorphism of endoscopic data.

## Test functions

Write $\pi_1,\pi_2$ for the projections of the two [auxiliary
extensions](Auxiliary.md) and $\rho$ for the identification of the
downstairs charts. `Transition` takes $\rho$ as a homeomorphism. Its
weight $w$ has values in $\mathbb C^\times$ and is constrained on
$\rho(\pi_1(p))=\pi_2(q)$ only. On this fiber product it is locally
constant in the relative topology, expressed using products of open
neighborhoods. It transforms by $\chi_1$ in the first central variable
and $\chi_2^{-1}$ in the second. These are the properties of the
transition function $\widetilde\lambda_{12}$ used at the test level.
The function and its two laws are inputs.

`Transition.testEquiv` realizes the formula on p. 38,

$$
 f_2(q)=w(p,q)f_1(p),\qquad \rho(\pi_1(p))=\pi_2(q).
$$

First choose one lift. The kernel description for $\pi_1$ writes any
change of lift as central translation, so the multiplier cancels the
inverse central character of $f_1$. To prove local constancy take open
neighborhoods $U,W$ of $p,q$ controlling the weight, shrinking $U$ to
make $f_1$ constant. The set
$W\cap\pi_2^{-1}(\rho(\pi_1(U)))$ is open by openness of $\pi_1$, and
every point there has a lift in $U$. The second character law gives the
required transformation of $f_2$. The image under $\rho$ of a compact
support bound downstairs is a compact support bound for $f_2$. The
formula is linear and its inverse interchanges the two charts and uses
the reciprocal weight.

## Matching representatives

`ChartIso` records an algebraic identification with group isomorphism
$i$ and displacement $a$, so the map of chart points is $x\mapsto
i(x)a$. The relation $i\theta=\operatorname{Int}(a)\sigma i$ makes this
compatible with twisted conjugation. `ChartIso.joint` asks for geometric
conjugators in the two extensions whose projections correspond under
$i$.

`TransitionClassStatement` isolates the class comparison needed for
stable sums. For two strongly regular lifts over corresponding points,
with the first projection itself strongly regular, it asks that each
transversal in the first stable class can be paired bijectively with a
transversal in the second. The paired representatives lie over
corresponding points and are simultaneous geometric conjugates of the
original pair. The extra regularity downstairs is explicit because
strong regularity upstairs alone need not give it. This statement
concerns the geometry of the two projections and makes no claim about
the value of a transition function or about orbital integrals.
