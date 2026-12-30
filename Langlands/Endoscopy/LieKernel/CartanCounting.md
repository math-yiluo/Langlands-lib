# A counting criterion for Cartan truncation

`CartanCountingStatement` isolates a sufficient condition for the two bounds
in `CartanTruncationStatement`. It is an internal formulation motivated by
the adjoint action of a split torus on weight spaces. Its hypotheses can be
stated in terms of a topological group and integer weights.

Let $\Gamma$ be a Hausdorff topological group with its Borel measurable
structure, $T$ a closed subgroup with Haar measure $dt$, and $K$ a compact
open subgroup of $\Gamma$. Suppose $h$ is a continuous real height with
compact open sublevel sets. Assume it vanishes at the identity, is invariant
under inversion and is subadditive under multiplication. Assume also that
the $dt$-measure of $\{t\in T:h(t)\le r\}$ is bounded by a polynomial
$A(1+r)^d$ for $r\ge0$.

Use an additive abelian group $L$ of parameters, a map $a:L\to\Gamma$
preserving the group law and a finite family of additive integer weights
$w_i$ on $L$. Assume distinct parameters give distinct $K$ double cosets
of $a(y)$. Fix compact sets $R,W\subseteq\Gamma$ and $b\in\mathbb N$.
The geometric hypothesis on the sequence of contributing sets $X_n$ is
that each $g\in X_n$ can be written as $u a(y)v$ with $u,v\in R$ such that
for every $z\in L$,

$$
\left(\forall i,\quad w_i(y)\le b(n+1)\ \Longrightarrow\ w_i(z)\le0\right)
\quad\Longrightarrow\quad a(z)\in W T W.
$$

The conclusion gives constants $A'>0$ and $d'\in\mathbb N$. For any $n$,
compact $C\subseteq\Gamma$ and $\epsilon>0$ there exist a compact open
$D\subseteq\Gamma$ and $m>0$ with

$$
\big|dt\{t\in T:p t q\in D\}-m\big|\le\epsilon m
\qquad(p,q\in C).
$$

At the same time $D\cap X_n$ is covered by at most $A'(n+1)^{d'}m$
double cosets of $K$. The constants work for all $C$ and $\epsilon$.
