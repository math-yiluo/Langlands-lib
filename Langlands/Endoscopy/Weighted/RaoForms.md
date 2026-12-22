# The orbit polynomial from an invariant pairing

Arthur, *The local behaviour of weighted orbital integrals*, §5, p. 246,
uses a square root of the absolute value of a polynomial on an open domain
in a Lie algebra. `RaoFormsStatement` gives a sufficient condition for
constructing such a polynomial for [the density transformation](RaoCovariance.md)
in the shift argument of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195. The criterion is a derived
linear algebra statement. This file states it without a proof.

## The two radicals

Let $\mathfrak g$ be a finite-dimensional Lie algebra over a nonarchimedean
local field $F$ with a symmetric nondegenerate invariant pairing $\beta$.
Let $i:F^\alpha\to\mathfrak g$ be injective and linear. Assume
$$
 V=i(F^\alpha)=U^\perp\subseteq\mathfrak p\subseteq U,
 \qquad [\mathfrak p,U]\subseteq U.
$$
In the grading interpretation $U,\mathfrak p,V$ are the steps of degrees
at least $-1,0,2$, respectively. The statement uses the displayed subspace
conditions directly. For a given set $O\subseteq F^\alpha$ assume that
$[i(x_0),U]=\mathfrak p^\perp$ for some $x_0\in O$.

The restriction of $\beta$ to $U$ has radical $V$. On $U$ consider also
$$
 B_x(a,b)=\beta([i(x),a],b)=\beta(i(x),[a,b]).
$$
The latter expression vanishes when either argument lies in $\mathfrak p$.
At $x_0$ the former expression shows that the right radical in $U$ is
$U\cap(\mathfrak p^\perp)^\perp=\mathfrak p$. Thus one can take for $P$
the determinant of the matrix of $B_x$ on $U/\mathfrak p$ in a fixed
basis, with the entries written as linear polynomials in the coordinates
of $x$. This explains the relation with the two forms in
[RadicalDensityStatement](../Tempered/RadicalDensityStatement.md).

The conclusion requires $P(x_0)\ne0$ and for every $x$ the equivalence
$$
 P(x)\ne0\quad\Longleftrightarrow\quad
 \{a\in U:[i(x),a]\in V\}\subseteq\mathfrak p.
$$
Indeed the set on the right is the left radical before passing to the
quotient. When $\alpha$ is empty, $i(x_0)=0$ forces
$\mathfrak p^\perp=0$, so $U=\mathfrak p$ and the polynomial is required
to be $1$.

## The character

Fix a closed subgroup $Q$ of a locally compact group $M$, a twisted
$M$-space $Y$ and a map $\xi:F^\alpha\to Y$. For each $q\in Q$ assume
a Lie automorphism $A$ preserving $\beta$ and $U$, inducing $S$ on
$\mathfrak p$ and $T$ in the coordinates of $V$. Assume $T(O)=O$,
$\xi(Tx)=q^{-1}\xi(x)q$ there, and $\Delta_Q(q)=|\det S|_F^{-1}$.
Here $\Delta_Q$ is the Mathlib modular character and the absolute value
is residue normalized.

The conclusion includes `RaoLinearAction` for the same polynomial.
The induced action on $U/V$ preserves a nondegenerate form, so its
absolute determinant is one. Hence $|\det(A|_U)|_F=|\det T|_F$.
Computing instead with $\mathfrak p\subseteq U$ gives
$|\det W|_F=\Delta_Q(q)|\det T|_F$ for the matrix $W$ on
$U/\mathfrak p$. Preservation of the bracket and of $\beta$ gives
$B_{Tx}(Aa,Ab)=B_x(a,b)$. These two calculations yield the matrix
conditions. The identification of $\Delta_Q$ with the inverse absolute
determinant on $\mathfrak p$ remains a hypothesis.
