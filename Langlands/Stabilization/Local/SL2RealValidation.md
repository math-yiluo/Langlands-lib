# The real split orbital identity on a spherical line

Take $G=\mathrm{SL}_2(\mathbb R)$, the split diagonal Levi, trivial
twist and character, and $\gamma=\operatorname{diag}(2,1/2)$. Use
the quotient coordinates, rotation mass one and unit coroot of
`SL2RealChart`. Let $b$ be the smooth bump about $17/4$ with inner
radius two and outer radius four. For $c\in\mathbb C$ use the test
$c\,b(\operatorname{tr}(g^tg))$. Write $H_2=\log 2$ and
$$
 h(H)=\int_{\mathbb R} b(e^{2H}+e^{-2H}+y^2)\,dy .
$$
`source` uses coefficient $c$ and unweighted orbital coordinate
$c h(H_2)$. Its Haar line is trivialized. Positivity of $h(H_2)$
allows `row` to descend multiplication by any scalar to the
orbital quotient.

With the Fourier and chamber conventions of `SL2RealKernel` and
`SL2RealSpherical` the two real numbers in `ValidationStatement` are
$$
 J=\int_{\mathbb R} b(17/4+y^2)\frac{\log(1+4y^2/9)}2\,dy,\qquad
 E=\int_{\mathbb R}\frac{h(H_2+x)}{2(1+e^{|x|})}\,dx .
$$
Both are strictly positive. The ordinary invariant value and its
principal endoscopic value are $c(J+E)$. The compact value and its
principal endoscopic value are $cJ$, independently of the displaced
traces, contours and cutoff. Indeed the ordinary spectral term
subtracted from $J$ is $-E$, while the compact spectral term is zero.
The latter agrees with the rank-one subtraction using the fully
normalized spherical intertwiner in Arthur, *The invariant trace
formula I*, pp. 335, 338 and 340–342. The raw integral uses Arthur,
*The local behaviour of weighted orbital integrals*, pp. 224,
230–231 and 233–234.

Here the even spherical trace is taken in the coordinates
$\mathcal F^{-1}h$. For example in upper triangular coordinates
$\operatorname{diag}(e^H,e^{-H})n(x)$ the change $y=e^Hx$ absorbs
the normalized induction factor $e^H$ in the constant term.
The sign component has mass one in total and the test is even.
These coordinates and the scalar identification in `SL2RealSpherical`
are inputs to this specialization. The analytic hypotheses are
`GammaOneStatement` and `GammaOneSeriesStatement` of IX.5.4.

For this split Levi the principal stable projection is the identity.
In the dual $\mathrm{PGL}_2$, the connected centralizer of a
nonidentity diagonal parameter is the diagonal torus. With the split
Levi action it is nonelliptic in the ambient group. Thus the proper
sum in `principalSystem` is empty. `principal` applies the stable
subtraction and principal inclusion to a row. In rank one the theta
row is $I_c-I$. `epsilonAt` evaluates the compact defect minus the
theta defect. It is zero and equals $I^{\mathcal E}-I$.

`Compatible` links this calculation to `RealKData.epsilon` on any
regular generator with a transfer presentation. It requires a compact
correction as in `AdmitsCorrection` and matching of the ordinary and
endoscopic compact and theta evaluations with the four rows above.
Then the constructed map evaluates to `epsilonAt`, and under
`ComponentLink` the invariant defect also has the computed value.
This is a compatibility assertion at the generator. Existence of an
ambient real K-space system realizing all those coordinates is outside
the assertion.

These formulas specialize Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, IX.5.4 (2) and the derivative
on p. 1070, IX.5.8, pp. 1078–1079, IX.5.13 (1), pp. 1083–1084,
IX.6.5, p. 1094, IX.6.10, pp. 1099–1100 and IX.8.3, pp. 1116–1117.
