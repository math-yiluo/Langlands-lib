# Probability Haar measure on the real dual torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.2, first paragraph on printed p. 936 (PDF p. 376), equips the quotient
of the real dual by the period subgroup with measure of total mass one.
VIII.1.3 uses its translates in the integral on p. 938 and (1) on p. 939.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

Write $V=\mathcal A_{\widetilde M}$ and $\Lambda=\mathcal A_{\widetilde M,F}$.
`FullLattice` expresses the hypothesis that a finite real basis of $V$
generates $\Lambda$ over $\mathbb Z$. This includes rank zero. It is a
hypothesis here, so using the result for a particular height image requires
establishing this property for that image.

In the `Spectral` scope, `dualValues` gives the evaluations defining the
topology of pointwise convergence on the algebraic real dual. `RealTorus Λ`
inherits the quotient topology and `torusBorel` takes its Borel sets.
The subgroup `periods Λ` consists of forms taking values in $2\pi\mathbb Z$
on the lattice. `SpectralMeasureStatement` asserts that this quotient is
compact Hausdorff and has a unique additive Haar probability measure $\sigma$.

The remaining assertions give the Fourier calculation behind the choice of
normalization. For $x\in\Lambda$, `phase x` is evaluated using a lift of the
torus variable. The statement gives its value for **every** lift $\mu$,
continuity, multiplicativity under addition, and the formula
$$
\int_{V^*/\Lambda^\vee} e^{i\mu(x)}\,d\sigma([\mu])
=\begin{cases}1&x=0,\\0&x\ne0.\end{cases}
$$
This is the character orthogonality consequence of the measure and period
conventions. In VIII.1.3 the negative exponential in the integrand contributes
`phase (-x)` on the imaginary part of the contour after choosing an origin.
