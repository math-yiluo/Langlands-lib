# Spherical tests on the real split orbit

Use $\mathrm{SL}_2(\mathbb R)$, its diagonal torus, the trivial character
and rotations $K=\mathrm{SO}(2)$. In `ChartStatement` the test is
$f(\operatorname{tr}(g^t g))$ for any smooth real $f$ vanishing on
$[9,\infty)$. The threshold fixes a convenient compact set. Smoothness
is expressed by extension to the full matrix space. Compact support on
the group and invariance on both sides by `turn` are separate conclusions.

Take $\gamma=\operatorname{diag}(2,1/2)$ and $n(x)$ upper unipotent.
Use the quotient coordinates $n(x)k$ with $dx\,dk$, where rotations
have mass one. In the height coordinate $\log|u|$ the positive coroot
has length one. The two Iwasawa heights of $n(x)$ are zero and
$\log\sqrt{1+x^2}$, the latter given by a lower triangular factor times
a rotation. The weight is the length of this interval. The discriminant
square root $|2-1/2|$ combines with $dx$ to give $dy$ for
$y=(2-1/2)x$. In these coordinates `slice y` is the conjugate with
upper-right entry $y$, and `raw` is the normalized weighted integral
$$
  \int_{\mathbb R} f(17/4+y^2)\,\frac{\log(1+(2y/3)^2)}{2}\,dy .
$$
The Lean statement checks the gap, conjugation, opposite triangular
factorization, integrability and the formula. The quotient coordinates
and measure are fixed in the definition. No general measure
disintegration theorem is needed here.

At height $H$ the ordinary spherical profile `height` integrates
$f(e^{2H}+e^{-2H}+y^2)$ in $y$. This is the unweighted slice at
$u=\pm e^H$, extended through $H=0$. The statement also gives
integrability in $y$, evenness and realization as a compactly supported
complex Schwartz function of $H$.

This specializes the regular integral and convex hull weight in Arthur,
*The local behaviour of weighted orbital integrals*, pp. 224, 230–231
and 233–234. The raw term enters the compact recursion of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.13 (1), pp. 1083–1084.
