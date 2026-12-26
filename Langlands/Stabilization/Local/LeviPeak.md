# The proper Levi limit in the multiplier argument

`LeviPeak.Statement` gives a sufficient set of analytic hypotheses for
the limiting step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.2, p. 1230,
(2)–(3). It uses the height cutoffs of X.7.1, pp. 1226–1227, and the
absolute convergence input of X.7.3, p. 1231. The ambient endoscopic
sum and the normalized discrete operators are those of the spectral
stabilization modules for X.5.1 and X.5.9.

## Height normalization

For a proper rational twisted Levi and its discrete model \(L\), `Cut`
records a function \(h\) in the adelic chart and compact tests
\(b_X(H_{\tilde M}(\cdot))h\), with \(b_X(X)=1\). This permits
evaluation at \(X\) without imposing compact support on \(h\). For the
label \(j=(\nu_{\tilde M},c_{\tilde M}^V)\), `height` is
`AdelicDiscreteModel.atHeight` applied to that test and evaluated at
\(X\). It includes the proper regular classes in the discrete operator.
Write this function of \(X\) as \(H_j\). `frequency` is its Fourier
transform with phase \(\exp(-2\pi i\langle X,p\rangle)\), with the
self-dual Euclidean measure on \(L.A\). Inversion uses the positive
phase, as in the definition of `atHeight`. The normalized operators
include the inverse central determinant of X.5.1, p. 1206.

## Assumptions and conclusion

For each ambient height \(X\) take a sequence \(h_{X,n}\) on the
Levi. With \(X\) fixed, `Shift` assumes integrability of the height
functions, continuity at zero, and the one-step law
\[
 \widehat H_{n+1,j}(p)=m(\xi_j(p))\widehat H_{n,j}(p).
\]
Here \(\xi\) records the ambient infinitesimal labels of the shifted
terms. The multiplier has modulus at most one on the initial support.
For each label, the part of the support where equality holds projects
to a countable set along some nonzero real linear form. This makes
explicit the exceptional-set condition needed from the additional
Levi directions. The existence of such a direction and the
identification of the shifted labels are inputs.

`Absolute` requires integrability at every label and summability of
the integrals of the absolute values. Under this condition at \(n=0\),
the same condition holds at every iterate. The series
\(\sum_j H_{n,j}(0)\) is absolutely convergent and tends to zero as
\(n\) increases.

On the ambient group, `Twists` specifies tests
\(g_{n,p}(a)=\exp(-2\pi i\langle H_{\tilde G}(a),p\rangle)g_{n,0}(a)\).
The unshifted discrete model already includes the determinant. No
additional determinant enters this change of test. The same multiplier
acts on the integrated operators at each \(p\), equals one at \(\nu\),
and has modulus strictly below one on all other contributing
infinitesimal characters. The initial twisted tests have fixed compact
types at each \(p\). The hypotheses include integrability in \(p\) of
the two initial absolute label sums together, measurability of the
iterated trace differences and continuity of the selected difference.

Write \(D_n(p)\) for the ordinary trace minus the transferred
distribution at \(g_{n,p}\). The comparison premise is
\[
 \int e^{2\pi i\langle p,X\rangle}D_n(p)\,dp
   = x\sum_j H_{X,n,j}(0)\qquad\text{for every }X,n.
\]
At \(X=0\) the left hand side retains the integral over
\(i\mathcal A_{\tilde G}^*\) in X.7.2 (2). The premise for all \(X\)
asks for the comparisons with the additional central Fourier phases,
allowing the Levi tests to vary with \(X\). Obtaining those comparisons
by central translations and identifying the corresponding Levi cutoffs
is separate input. The integral at \(X=0\) alone does not give
\(D_n(0)\). The limit gives a vanishing inverse Fourier transform
of the selected trace difference at every \(X\). Fourier inversion
then gives equality for every \(p\), in particular at \(p=0\), summed
over outside labels as on p. 1230 before X.5.4 (ii).

This step starts after the comparison and the choice of multiplier.
It does not assert that arbitrary tests satisfy the geometric hypotheses
of X.7.2, that a cutoff presentation realizes the epsilon construction,
or that the comparison holds without those hypotheses. The named
spectral input `AdelicDiscreteDecompositionStatement` supplies the
semi-finite expansion of the transferred distribution.
