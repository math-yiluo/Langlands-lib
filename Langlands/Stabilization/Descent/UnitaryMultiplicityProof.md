# The identity summand and its representative for $\mathrm{SU}(3,1)$

`unitaryMultiplicity` proves [UnitaryMultiplicityStatement](UnitaryMultiplicity.md).
It computes the contribution of the ordinary identity class in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.4, p. 920, (3)–(4) (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## The two factors

Let $q$ be the pair obtained by applying the supplied comparison to the
positive readout at the transporter with matrix $g(C.a)$. By
[unitaryEllipticity](UnitaryEllipticityProof.md), the chamber fix set of
$q$ is $\{1\}$. Its cardinality is therefore $n=1$. Independently,
[Chart.stablePoints_eq_full](UnitaryCentralizerProof.md) identifies the
stable image at the rational identity with the full rational twisted
centralizer. The subgroup inside that centralizer is the whole group, so
its index is
\[
 k=[Z_G(1\theta;\mathbb Q):I_{1\theta}(\mathbb Q)]=1.
\]

## Counting all returns

Assume $1\in U_v$ for all but finitely many places. For all sufficiently
large finite $V$, [unitaryProfile](UnitaryProfileProof.md) puts the base
transporter $b$ in the fibre of its profile, hence in the outside set.
For every finite representative family $R$ at such a $V$, it also gives
a returning $d\in R$ in that fibre.

Write $f$ for the double class map of `Chart.inclusion`. The equality of
geometric stable and full images `Chart.geomStable_eq_full` allows us to
apply [Chart.returns_iff_doubleClass](UnitaryRationalFibreProof.md) to this
inclusion. Every returning $y\in R$ satisfies $f(y)=f(b)=f(d)$, even
without imposing a profile condition on $y$. Since `Represents` includes
injectivity of $f$ on $R$, we get $y=d$. Thus the full returning subset
$E$ has cardinality one. This gives $|E|k=n$ as in (4). Summing the constant
value $ka$ over $E$ and substituting the three counts gives the contribution
in (3) for every $a\in\mathbb C$,
\[
 n^{-1}\sum_{d\in E} k a = n^{-1}|E|k a = a.
\]

## Choosing the base

`DescentPlaces.Represents.withBase` takes
\[
 R_1=\{b\}\cup\{y\in R\mid f(y)\ne f(b)\}.
\]
Every element lies in the outside set. The retained elements have distinct
images by injectivity on $R$, and their images all differ from $f(b)$.
Each class previously covered by $R$ is still covered, either by $b$ or by
its original representative. Hence $R_1$ again satisfies `Represents`.
By the return criterion, membership is unchanged for every nonreturning
transporter. This construction also works when $b$ already belongs to $R$.
It assumes a finite family is given and allows other ordinary classes in
the stable class.
