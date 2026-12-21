# Haar disintegration at determinant norm one

`kpArchUnitDet K n` is the kernel of the infinite determinant norm. For
positive rank $n$, let $z(t)$ be the scalar of log idele norm $t$ and
$d(g)$ the logarithm of the determinant norm divided by $n$.
`kpArchNormalize` sends $g$ to $z(-d(g))g$ in the kernel. The scalar addition
law, centrality and the height translation formula give the topological
group isomorphism `kpArchUnitDetProduct` with forward map
$(u,t)\mapsto z(t)u$ and inverse $g\mapsto(z(-d(g))g,d(g))$.

For any full left Haar measure $m$, `kpArchUnitDetHaar` is the unique
measure $\eta$ such that the forward map sends $\eta\otimes dt$ to $m$,
where $dt$ is Lebesgue measure. To obtain it, transport a product Haar
measure and absorb the positive Haar ratio into the kernel factor.
Injectivity of transport and evaluation on rectangles with second factor
$[0,1]$ give uniqueness. Fubini yields `kpArchUnitDet_integral` for
integrable functions.

`integratedKernel_eq_kpArchUnitDet` applies this formula to the action of a
smooth compact kernel $k$ in a unitary representation $\pi$. On a vector
$w$ with $\pi(z(t))w=e^{itb}w$, it gives

$$
\pi(k)w=\int_{\ker |\det|}\left(\int_{\mathbb R} k(z(t)u)e^{itb}\,dt\right)
\pi(u)w\,d\eta(u).
$$

The test times the orbit vector is continuous with compact support. Moving
the scalar past $u$ then gives the indicated inner Fourier average, with
the sign convention of `kpBlockCentralAverage`.
