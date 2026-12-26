# Nonzero evaluations on the geometric Hecke space

J. Arthur, *A stable trace formula I. General expansions*, §1, pp. 13–14
and pp. 18–19, (1.4), supplies the Hecke space and the convention for
measured orbital integrals. The following argument obtains the local
tests needed to control an orbital measure from a series and an explicit
density hypothesis.

`ArchEntry.continuous` composes projection to one archimedean place, left
multiplication, a rational matrix entry and the isometric completion
embedding into $\mathbb C$. A smooth test locally agrees with a continuous
function of finitely many such coordinates. This gives
`SmoothOnDomain.continuousAt` on each component.

`GeometricTests.ApproximatesSmooth` requires every smooth test of compact
support modulo the center with the prescribed inverse character to lie in
the closure of the test space for pointwise convergence. For the Hecke
space this is a density hypothesis on the functions of finite compact
type. `shiftBy` translates on the left by an arbitrary height element
on each component. The translated function still satisfies the character
law by centrality. Smoothness follows by changing the origins of the
archimedean coordinates. Translating the compact support bound by the
inverse element works because the translation is continuous, commutes
with the central action and carries the nonzero set into the original
nonzero set. No preservation of finite compact type is needed.

Given `UnipotentBoundedStatement` and a unipotent series, the component
index set contains a representative of the class of $1$. Its orbital
basis vector is nonzero. The ratio in the component series is a unit,
so its measured integral is nonzero on some test. That test must have
a nonzero value at some point $y$ on the component. For a prescribed
point $a$, translate by $ya^{-1}$ on this component and by $1$ elsewhere.
If every test vanished at $a$, the pointwise closure would also vanish
there. This contradicts the value of the translated function at $a$.
Thus `UnipotentSeries.exists_nonzero` gives a test nonzero and continuous
at $a$ under the density, smoothness and compact support hypotheses.
