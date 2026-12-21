# Generic purity of a simple perverse sheaf with lisse cohomology

Let $X$ be a reduced, irreducible, smooth affine scheme of relative
dimension $d$ over a finite field $k$, separated and of finite type.
Take a prime $\ell$ invertible in $k$ and a coefficient embedding
$\iota\colon\overline{\mathbf Q}_\ell\to\mathbf C$. Suppose $K$ is a
simple middle perverse sheaf on $X$ with lisse ordinary cohomology and
its canonical Weil realization is mixed of weights at most $w$.

`SimpleLissePureStatement` asserts that there is a quasi-compact open
immersion $j\colon Y\to X$ over $k$ with dense image and $Y$ affine,
separated and of finite type. Restriction preserves the perverse heart,
and $j^*K$ is simple and arithmetically pure of some real weight $v\leq w$.
Here `ArithmeticPure` imposes the upper bound on the realization and
the opposite bound on its Verdier dual.

This isolates the smooth open part of the argument in
Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.3.4, printed p. 136.
In the convention for complexes used here the relevant ordinary
cohomology is in degree $-d$, so its punctual weight is $v-d$.
Purity on the boundary requires a further intermediate extension argument.
