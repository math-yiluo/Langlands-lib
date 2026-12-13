# Simultaneous reproduction of a bifinite coefficient

The coefficient condition in Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 8.53(a), printed p. 260, motivates the following
construction. It applies to a continuous function $f$ on a topological group
$G$ and a compact subgroup $K$ with normalized Haar measure $\nu$. The space
`translateSpace` is the complex span of $g\mapsto f(agb)$ for $a,b\in K$.
We derive a single weight reproducing $f$ by integration from either side
when this span is finite dimensional.

## Finite-dimensional spaces on the compact group

Write $U$ for the translate space. For $g\in G$ set $A_g(k)=f(kg)$ and
$B_g(k)=f(gk)$. Their joint span $V$ in $C(K,\mathbb C)$ is finite
dimensional. Indeed, sending $k$ to the corresponding left or right translate
of $f$ gives two maps $K\to U$. Composing these with evaluation at $g$ gives
$A_g$ and $B_g$, so their span lies, after forgetting continuity, in the sum
of the images of two linear maps from $U^*$. Forgetting continuity is injective.

Each $A_g$ is left finite since its left translates come from restricting
elements of $U$ along $k\mapsto kg$. Each left translate of $B_g$ is another
$B_{g'}$. The subalgebra `finiteWeights` therefore contains $V$.

`exists_weight` uses the Riesz representation of evaluation at $1$ in the
image of $V$ in $L^2(K,\nu)$, as in the evaluation argument of
`Langlands.Analysis.CompactPolynomialReproducingWeight`. Haar measure has
full support, so continuous functions embed injectively. Taking the complex
conjugate of the representing vector in $V$ gives a left-finite continuous
weight $a$ with $\int_K a(k)u(k)\,d\nu(k)=u(1)$ for every $u\in V$.
Applying this to both families gives `exists_bifinite_weight`.

## Application to a representation

For an admissible Hilbert representation $\pi$, `average` is the continuous
linear operator $P$ defined by integrating $a(k)\pi(k)$ on each vector.
The weight belongs to a finite-dimensional continuous matrix representation
of $K$ under left translation. Admissibility and the weighted orbit
intertwiner construction then imply finite rank (`finite_average`).

For $f(g)=\ell(\pi(g)x)$, moving continuous linear functionals through the
integrals and applying right and then left reproduction gives
$\ell(P\pi(g)Px)=f(g)$ for every $g$ (`exists_reproducing_average`).
Only the coefficient itself needs to be bifinite.
