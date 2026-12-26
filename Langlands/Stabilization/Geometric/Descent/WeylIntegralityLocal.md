# Integrality of the generalized Weyl polynomial at one place

`LocalWeylIntegralityStatement` is the local form of the first conclusion of
`DescendantLevelsStatement`. It isolates the coefficient integrality needed to
apply admissibility in the argument after James Arthur, *A stable trace
formula II. Global descent formulas*, §1, (1.5), pp. 12–13
(`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`). Arthur
does not state coefficient integrality there: (1.5) defines the subgroup, and
the paragraph that follows invokes Kottwitz for its hyperspeciality and for
the independence of its conjugacy class from the conjugator. Integrality is
the intermediate step that lets the admissibility test of the generalized
Weyl polynomial (Arthur, *A stable trace formula I. General expansions*, §1,
pp. 15–16, `arthur-stable-trace-formula-I`) give a
unit trailing coefficient outside a finite set of places. The lattice
argument below explains why integrality holds for every point, without
semisimplicity. This file states the theorem and does not prove it.

## Statement

Let $k$ be a field of characteristic zero and $L$ a nonarchimedean local
field with a $k$-algebra structure. Let $q:G\to Q$ be a quotient of connected
reductive $k$-groups by a central induced torus $Z$ (`CentralQuotient`). Let
$M$ be an integral model of $G_L$ over $\mathcal O_L$ (`LocalFieldIntegralModel`)
whose group is reductive, and let $K=M(\mathcal O_L)\subseteq G(L)$ be its
coefficient integral points. Let $x\in Q(k)$ and let $x_L$ be its image in
$Q(L)$ (`GaloisPoint.extend` applied to `rationalCoeffEquiv`). If for some
$g\in G(L)$

$$
 q(g)\,x_L\,q(g)^{-1}\in q(K),
$$

then every coefficient of the generalized Weyl polynomial
$\det\bigl((1+X)I-\operatorname{Ad}(x)\bigr)$ on the Lie algebra of $Q$
(`weylPolynomial`) has image in $L$ lying in the valuation ring
$\mathcal O_L$.

The base field $k$ is an arbitrary field of characteristic zero because only
the base change to $L$ enters: the Weyl polynomial of $x_L$ in $Q_L$ is the
image of that of $x$. The global statement uses $k=F$ a number field and
$L=F_v$ a completion at a finite place.

## Mathematical reason

The Weyl polynomial is invariant under conjugation, so it is that of
$q(c)$ for some $c\in K$. Since the kernel of $q$ is a torus, $q$ is smooth
and its differential $\mathrm dq$ is surjective. The Lie algebra of the
reductive model $M$ is an $\mathcal O_L$-lattice in the Lie algebra of $G_L$
preserved by $\operatorname{Ad}(c)$, so its image under $\mathrm dq$ is an
$\mathcal O_L$-lattice in the Lie algebra of $Q_L$ preserved by
$\operatorname{Ad}(q(c))$. In a basis of this lattice the matrix of
$\operatorname{Ad}(q(c))-1$ has entries in $\mathcal O_L$, hence so do the
coefficients of its characteristic polynomial.
