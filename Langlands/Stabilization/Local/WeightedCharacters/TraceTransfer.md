# Geometric stabilization and the compact trace

`TraceTransferStatement` states the tempered and continuation steps of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.5(i), p. 1196, formula (1). It applies separately to the tempered
inducing data obtained by descent. The last conclusion gives equality of
the corresponding Fourier coefficients.

## Geometric input

Fix $M'$ elliptic relevant for $\tilde M$ and a compact orbital class $f$
on $\tilde G$. In `LocalComparison` take $\Lambda$ to be the Levi interval
above $\tilde M$ and $m$ the inducing Levi. Write
$x_L={}^c\theta_L^G(f)$ for the ordinary compact comparison, computed by
the recursion of `CompactTheta`. Use the translates, matrix coefficients,
transfer representatives and stable projections of `EndoscopicComparison`.
Over $m$ the single translate $t$ has datum $M'$. The definition `transfer`
takes the stable projection of its transfer representative.

`Geometry` records both invariant weighted orbital integrals as linear
functionals on compact classes, with source indices regular in the ambient
group. `Stabilized` requires equality for each comparable pair in the
interval. In the application these are the proper ambient hypotheses of
X.3.5 and stabilization in $\tilde G$ down to and including $\tilde M$.
`ThetaComparison` is the implication from these hypotheses to the regular
matching rows of compact theta, with determination by these rows. This is
the input from the geometric theory of VIII.3.8 and VIII.4.3 (pp. 968,
973–974), and IX.6.11 as invoked on pp. 1192–1193. The statement uses that
input and does not establish the geometric comparison itself. For each
$L$ and translate $u$ it yields equality in the stable quotient between
`thetaE` and the transfer of $x_L$.

## Spectral line

`TraceLine` uses a complex line through the spectral parameters on which
real arguments parametrize unitary twists. `K` and `K'` are the ordinary
and auxiliary non-invariant weighted characters on compact tests. The
single-group trace formula supplies their meromorphy and their values on
these twists. At $y\in\mathbb R$ the ordinary value is the trace of the
transferred representation on the Levi map. This is written as $\tau_y$
after transfer of the Levi map, where $\tau_y$ is the stable trace on
$M'$. In the endoscopic groups one uses $\tau_y$ on the stable projection
of the Levi map. The common stable quotient is indexed by `base`.

The recursions for $\theta$ and its analogue $\eta$ use the respective
compact Levi maps. `stable` identifies the stable projection of the
representative used in `thetaE` with `StableSystem.stableTheta` applied
to the transferred $f$. Thus the two sides of (1) can be formed without
choosing any trace off the unitary twists. They are
$$
 E(z)=\sum_s i_{M'}(\tilde G,G'(s))\,{}^c(SI)_{M'}^{G'(s)}(z,f^{G'(s)}),
 \qquad O(z)={}^c I_{\tilde M}^{\tilde G}(z,f).
$$
The conclusion is $E(y)=O(y)=\tau_y(x_M^{M'})$ for real $y$, meromorphy
of both sides and equality on a punctured neighborhood of each $z$. At a
point of continuity of both functions their values agree as well.

In `TraceContour` the line may depend on the point of the contour. Choose
a regular parameter on each line and use the same measure and exponential
factor on both sides as in `contourCoefficient`. Equality of the resulting
integrals follows from equality of the integrands. This last comparison
makes no assertion of integrability. For the character interpretation use
admissible contours and convergent coefficients as in `CompactSpectral`.
