# Inducing invariant linear forms by integration along the radical

Arthur, *A stable trace formula. I*, §1, pp. 16–18 and 22–23, requires
conjugation invariance of distributions and gives induction by the
pairing (1.7). This is a derived transformation law for that pairing.

Take `ParabolicFactors` in a second countable locally compact Hausdorff
group $G$. Thus $G=PK$ with $P$ closed, $K$ compact and $P=MU$ an internal
semidirect product with continuous Levi projection $q$. The factors $G$,
$M$ and $U$ are unimodular. Write $\delta$ for the modulus of the action
of $M$ on Haar measure on $U$. For $a\in G$, `normalizedSlice` is
$$
 R_a f(m)=\delta(m)^{1/2}\int_U f(a^{-1}mua)\,du.
$$
The same Haar measure is used throughout. Lean's integral is zero for a
nonintegrable function. This transformation law also holds with that
convention and does not establish convergence of the radical integrals.

`ParabolicDistributionStatement` asserts
$$
 R_{pa} f(m)=\Delta_P(p) R_a f(q(p)^{-1}m q(p)),
$$
with $\Delta_P$ the modular character in Mathlib's convention. Suppose
$\iota:L\to M$ is a homomorphism for which every conjugation by an
element of $M$ on the image is induced by some conjugation in $L$.
Let $d$ be a linear form on a subspace of functions on $L$, invariant
on pairs of conjugate functions there. Assume $s_a=R_a f\circ\iota$
belongs to this subspace for every $a$ and $k\mapsto d(s_k)$ is continuous
on $K$. Then $\phi(a)=d(s_a)$ is continuous on $G$, transforms by
$\phi(pa)=\Delta_P(p)\phi(a)$, and satisfies
$$
 \int_K\phi(kg)\,dk=\int_K\phi(k)\,dk\qquad(g\in G).
$$
Any Haar measure on $K$ works. Right translation of the conjugator by $g$
amounts to replacing $f(x)$ by $f(g^{-1}xg)$. Here $d$ is applied before
integration over $K$. Passing $d$ through this integral for a specific
space of tests requires a separate justification.
