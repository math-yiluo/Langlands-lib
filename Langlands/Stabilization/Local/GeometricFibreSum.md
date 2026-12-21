# Summation over a stable fibre

`GeometricFibreSumStatement` gives the two finite summations in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.2, printed pp. 1152–1153, on the endoscopic side of the lemma.
It compares the coefficient before grouping into outer orbits, the one in
(1), and the rational weights in the lemma. The comparison works for any
complex function on the endoscopic fibre.

## Indices and hypotheses

Use `EllipticCharts` with source \(\tilde M\) and fix a regular point
\(g\) of that chart. The field is equipped with a locally compact ring
topology. The source group scheme is affine and locally of finite type.
Take a finite transversal \(T\) of the rational classes in the stable
class of \(g\). For each datum \(D\), write \(Z_D\) for the matching
stable classes, \(O_D\) for `D.Out`, and \(o_D=|O_D|\). Use finite
enumerations of the data, the sets \(Z_D\), and the orbit sets, with
\(O_D\) finite. Assume that each outer group acts freely in the sense of
`OuterCharts.Free`. Write \(E=\coprod_D O_D\backslash Z_D\), given by
`XE A g`, and denote `fibrePair A g D z` by \([D,z]\).

The conclusion first supplies finiteness of \(X(y)\) for each \(y\in T\).
Use a twisted split component, regular centralizer models and
`EllipticMeasure` data there. Write \(q_y\) for the neutral quotient mass
and \(c_y\) for the rational centralizer index, so `fullVolume` gives
\(c_y q_y\). Use the split-centre action to compute \(i_D=i(\tilde M,D)\)
by `endoscopicCoefficient`. The value \(t\) of `dTheta` is required to
be the same for all the norm charts. For each \(e=(D,[z])\in E\) take a
positive integer \(r_e\) and a positive real \(v_e\). In X.3.2 these
are the endoscopic stable-class count (in the K-group at archimedean
places) and the endoscopic centralizer mass modulo the split component.
Assume for all \(e,y\) the identity
\[
 i_D=o_D^{-1}r_e v_e^{-1}d(\theta_D)^{-1} k(y)^{-1} c_y q_y ,
\]
where \(d(\theta_D)\) denotes `dTheta` computed in the chart of \(D\).
This identity and freeness are inputs from local endoscopy, vol. 1,
I.4.17, pp. 111–112, preceding (4) and in (5). The choices of realizations
and measures have the scope specified in `EndoscopicFibre` and
`GeometricWeights`.

## Equalities

For \(f:E\to\mathbb C\) put \(B(e)=i_D r_e^{-1}v_e f(e)\). Then
\[
 \sum_D\sum_{z\in Z_D} B([D,z])
 =\sum_{e=(D,[z])\in E} o_D B(e)
 =\sum_{y\in T} i'(y)t^{-1} x(y)^2 \sum_{e\in E}f(e).
\]
This uses counting measure on rational components and on all finite index
sets. It requires no choice of normalization for the values of \(f\).
The statement concerns the finite sums at a fixed stable class. Applying it
to the trace formula also requires the orbital expressions to descend to
\(E\) and the elliptic measures to disintegrate over stable classes.
