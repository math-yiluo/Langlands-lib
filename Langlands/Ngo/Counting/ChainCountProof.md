# The three twisted counts of a chain

`Langlands.Ngo.Counting.chainCount` proves
[`ChainCountStatement`](ChainCount.md). It gives the geometric point
calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Example 8.1.15, pp. 141–142, and its fixed regular point specialization
used in Proposition 8.3.8, pp. 153–154.

Write $q=|k|$, $A=\ker c$ and $i=c(s)$. We write the lattice additively,
so its origin is $0$ and its generator is $1$. Let $\epsilon$ be $1$ for
the split action and $-1$ for the nonsplit action. The proof uses the
supplied orbits, incidence and torus coordinate without choosing a
splitting of the extension $P$.

## Displacements and fixed points

The orbit bijection makes both parametrizations injective. By equivariance,
$\tau(r(g))=r(\sigma(g)s)$, so line indices transform by
$j\mapsto\epsilon j+i$. For the split action `periodic_translation`
shows by induction that $\tau^n(r(1))$ lies on line $ni$. A positive
period gives $ni=0$, hence $i=0$.

To compute the displacement $d$ of $z(0)$, `node_origin` applies
incidence at the identity and at a lift of $-1$. The image of the
common node must have its index in both

$$
\{i,i+1\}\quad\text{and}\quad \{i-\epsilon,i-\epsilon+1\}.
$$

Their common index is $i$ in the split case and $i+1$ in the nonsplit
case. For the latter action `node_fixed` translates the origin by a lift
of $j$ to get $\tau(z(j))=z(-j+i+1)$. Thus a fixed node exists exactly
when $2j=i+1$ has an integral solution, or equivalently when $i$ is odd.

A fixed regular point gives a fixed line. Its equation forces $i=0$
for the split action and $2j=i$ for the nonsplit action. Conversely, if
$i$ is even, `regular_fixed` lifts $i/2$ to $g\in P$. The line is fixed
in either case, so $\sigma(g)sg^{-1}\in A$. By the Lang surjectivity
in [`torusKernel`](TorusKernelProof.md) we can choose $a\in A$ with

$$
a\sigma(a)^{-1}=\sigma(g)sg^{-1}.
$$

Commutativity gives $\sigma(ag)s=ag$, making $r(ag)$ a fixed point.

## Twists and signs

The same torus theorem gives $N=|A^\sigma|=q-\epsilon$.
[`twoOrbitMass`](TwoOrbitMassProof.md) then gives finiteness of the
twisted groupoid and its two contributions. Each twist takes the image
of its chosen origin back to that origin, so the lattice indices of
the twists are $-i$ and $-d$. For the weight `twistWeight` attached to
$\chi\circ c$ the scaled mass is

$$
N\left(\chi(-i)+\frac{\chi(-d)}{N}\right)=N\chi(-i)+\chi(-d).
$$

In `scaled_sum` the cancellation uses $q>1$ and characteristic zero
of the coefficient field. In the split case $i=d=0$. In the nonsplit
case surjectivity of $c$ and invariance of $\chi\circ c$ give
$\chi(-j)=\chi(j)$ for every $j$. Thus $\chi(2j)=1$, and the assumed
$\chi(1)\ne 1$ forces $\chi(1)=-1$. The lemma `parity_character`
writes any integer as twice its quotient by two plus its remainder,
so this rule also covers negative displacements.

| Action and displacement | $N$ | $\chi(-i)$ | $\chi(-d)$ | Scaled mass |
| --- | ---: | ---: | ---: | ---: |
| Split, $i=0$ | $q-1$ | $1$ | $1$ | $q$ |
| Nonsplit, $i$ even | $q+1$ | $1$ | $-1$ | $q$ |
| Nonsplit, $i$ odd | $q+1$ | $-1$ | $1$ | $-q$ |

A fixed regular point forces even displacement, giving $q$ for either
action. This is the count used after the reduction to the chain in
Proposition 8.3.8, where the generator corresponds to $\alpha^\vee$.
The geometric construction of the chain and the equivalence with the
Springer fibre quotient lie outside this calculation.
