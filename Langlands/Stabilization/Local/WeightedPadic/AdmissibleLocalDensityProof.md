# Local densities at semisimple points

`admissibleLocalDensity` proves `AdmissibleLocalDensity` from `CharacterReduction`
by applying `localDensityDescent` to `Endoscopy.Generic.semisimpleTwistedChart`
and `Endoscopy.LieTrace.conicGermDensity`.

Fix a distribution $T$ satisfying the scalar equivariance and convolution
kernel hypotheses, and a point $s$ with semisimple twisted adjoint differential.
The first theorem supplies a chart $Q$ centered at $s$ with a product measure
on a box $U \times V$. The reduction chooses the compact group used for
averaging inside the kernel of the character. Averaging then factors $T$ on
product tests into integration in the first variable and a distribution
$\delta$ in the transverse Lie algebra variable.

Transport of the transverse fibers gives the scalar action on the germ of
$\delta$, and the convolution kernel hypothesis gives the conic test
vanishing. These are the two distribution hypotheses of the second theorem.
It represents $\delta$ near zero by an integrable function $d$.

The reduction takes a measurable representative of $d$, pulls it back by
the transverse coordinate of $Q^{-1}$ on the box image, and extends by zero
to obtain $D$. The product measure identity and the finite volume of $U$
give integrability on the group. For a compact open subgroup $S \subset V$
inside the region of agreement with $d$, the product test formula extends
by finite tensor expansion to every Schwartz–Bruhat test supported in
$Q(U \times S)$. This open neighborhood of $s$ therefore satisfies
$T(f)=\int f(y)D(y)\,dg(y)$ for all such tests.
