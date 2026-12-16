# Continuous one-cocycles and torsion in the coinvariants

`Langlands.ProfiniteCohomology.h1EvalTorsion` proves
[`H1EvalTorsionStatement`](H1Torsion.md). Let $G$ be a compact topological
group, $\sigma$ a generator of $\widehat{\mathbf Z}$-type, and $A$ a smooth
representation over a commutative ring. Write $q$ for the projection to
$A_\sigma=A/(\sigma-1)A$ and put
\[
N_n a=\sum_{i=0}^{n-1}\sigma^i a.
\]
The proof works with locally constant inhomogeneous cochains as in
[`Dimension/Procyclic`](Dimension/Procyclic.md). It uses the following
calculation for each individual vector, allowing $A$ to have elements of
infinite order.

## The norm criterion in the quotient

`hasVanishingNorm_iff_isOfFinAddOrder` works for any $\sigma\in G$.
Since $q(\sigma x)=q(x)$, induction on $i$ gives $q(\sigma^i a)=q(a)$.
Thus $q(N_n a)=nq(a)$, so a positive vanishing norm gives a torsion class.

Conversely, if $mq(a)=0$ for some $m>0$, choose $b$ with
$ma=(\sigma-1)b$. Smoothness makes the intersection of the stabilizers
of $a$ and $b$ open. By compactness `exists_pow_mem_of_isOpen` gives
$r>0$ with $\sigma^r$ in this intersection. The summands of $N_{mr}a$
repeat in blocks of length $r$ by the choice of $a$'s period. Applying
$N_r$ to the difference $\sigma b-b$ gives a telescoping sum, so
\[
N_{mr}a=mN_ra=N_r(ma)=N_r((\sigma-1)b)=\sigma^r b-b=0.
\]

## Values on the generator

For a continuous cocycle $F$, `hasVanishingNorm_cocycleFun` uses the
cocycle identity to get $F(1)=0$ and, by induction,
$F(\sigma^i)=N_i F(\sigma)$ for $i\ge 0$. Local constancy gives a
neighborhood of $1$ where $F$ vanishes. In a compact group $1$ is a
cluster point of the powers as $i$ tends to infinity
(`mapClusterPt_one_atTop_pow`), so some positive power lies there.

For the converse, `IsZHatGenerator.exists_cocycle_of_hasVanishingNorm`
uses the identity
\[
N_{i+j}a=N_i a+\sigma^i N_j a.
\]
If $N_n a=0$ for $n>0$, taking $j=n$ shows that $i\mapsto N_i a$ is
periodic with period $n$. Take a homomorphism
$\varphi:G\to\mathbf Z/n$ with open kernel and $\varphi(\sigma)=1$.
Define $F(g)=N_s a$ for the least nonnegative representative $s$ of
$\varphi(g)$. Then $F$ is locally constant and periodicity gives
$F(\sigma^i)=N_i a$ for every $i\ge 0$, including $F(\sigma)=a$.

The addition identity says that the degree-one differential of $F$
vanishes on pairs of natural powers. These pairs are dense in $G^2$
since the integer powers are dense and `denseRange_zpow_iff_pow` applies
by compactness. Smoothness makes the differential locally constant, so
it vanishes everywhere. The proof packages $F$ as a cycle in the complex
of locally constant cochains.

## Image on cohomology

Every class in $H^1(G,A)$ has a cocycle representative $F$.
`H1Eval_cohomology_class_apply` evaluates its class at $q(F(\sigma))$,
which has finite additive order by the two criteria above. Conversely,
for a torsion class in $A_\sigma$, choose any representative $a$. The
norm criterion and the construction give a cocycle with value $a$, whose
cohomology class maps to the given class. Together with `H1Eval_injective`
from `Dimension/Procyclic`, this identifies $H^1(G,A)$ with the torsion
subgroup of $A_\sigma$.
