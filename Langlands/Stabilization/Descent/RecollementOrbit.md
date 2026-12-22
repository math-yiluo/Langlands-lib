# Cancellation on translation orbits

`RecollementOrbitStatement` gives the linear and summation argument
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.10, pp. 726–728, (14)–(16). It starts with cancellation
of the functions of recollement, as in (16), and ends with vanishing of
both the orbit sums and the full weighted sum of (14).

## Distribution identity

For a finite index set $Z$, a `RecollementOrbit` records a topological
space $X$ with distinguished point $\epsilon$ and a relation `stable`
modeling stable conjugacy. A complex test space $T$ has a linear evaluation
map into functions on $X$. A distribution $D$ in the algebraic dual of $T$
annihilates any test whose evaluation vanishes on a neighborhood of
$\epsilon$ closed under `stable`. For each $z$, an endomorphism $m_z$ of
$T$ acts in evaluation by multiplication by $\widetilde\lambda_z$.
The transported distribution is $D\circ m_z$. This models the dual action
of $(\iota(z)^M)^{-1}\circ\iota(z)^L$ on p. 728.

The predicate `Cancels` says that $\sum_z\widetilde\lambda_z$ vanishes
on a single such stable neighborhood. The first assertion is then
$\sum_z D\circ m_z=0$ in the dual of $T$.

## Orbit and global sums

Choose a base parameter to identify the parameter coset of (14) with a
commutative group $B$. Take a finite subgroup $Z\le B$ of translations,
a weight $w$ modeling $X(\tilde s)$ of (14), and local orbital values
$O_v(s)$ indexed by a finite set $V$. Suppose
$$
 t(s)=w(s)\prod_{v\in V} O_v(s)
$$
has finite support. This allows an infinite group $B$. At each $s$ with
$t(s)\ne0$, assume the weight is constant on $Zs$ as in (15). Suppose
there is a `RecollementOrbit` at this base point satisfying `Cancels`, a
subspace $S$ of the dual containing all the transported distributions,
and a linear functional $A$ on $S$ giving the comparison on p. 728,
$$
 \prod_v O_v(zs)=A(D\circ m_z)\qquad(z\in Z).
$$
Restricting the domain of $A$ allows the orbital functional to be defined
only on the required distributions, as in the discussion on p. 744, (30).
Then $\sum_{z\in Z}t(zs)=0$ for every $s$ and $\sum_{s\in B}t(s)=0$.
The scalar $c$ outside the sum in (14) can be absorbed into $w$.

The statement assumes the support, transfer comparison and multiplier
identity. It does not construct the auxiliary data or assert that the
orbital functional exists for arbitrary distributions.
