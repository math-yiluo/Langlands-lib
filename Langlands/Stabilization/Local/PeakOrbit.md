# The exceptional frequencies of a separating multiplier

In the proof of X.7.2, p. 1230, Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. II, choose a multiplier whose powers in
(3) tend to zero almost everywhere. `PeakOrbit.Statement` gives a
sufficient parameter criterion for this step and makes the uniformity
in the choice of multiplier precise. The peak input is `AdmitsPeaks` of
the adelic spectral theory, from the argument of X.5.4(i), p. 1212.

Let `P` realize the semi-finite coefficients `d` on the ambient adelic
spectrum `S` with spectral norms `N`. Let the transferred family `B`
satisfy the inputs of the adelic discrete decomposition. Take an adelic
test set \(U\) admitting peaks and containing all the tests
\[
  g_p(a)=\exp(-2\pi i\langle H_{\tilde G}(a),p\rangle)g_0(a)
\]
in the coordinates of `P.B.height`. Fix a Hermitian infinitesimal
character \(\nu\).

Let `L` be the second discrete model, whose real height space `L.A`
parametrizes the imaginary frequencies by the inner product. On the
specified index set \(s\), assume that the shifted ambient infinitesimal
characters \(\xi_j(p)\) are Hermitian and that their real sizes at
zero have a common upper bound. `ImaginaryShift` requires representatives
\(\Lambda_j+T_jp\) on a split Cartan of the complexified Lie algebra
at infinity. Here \(T_j\) is real linear and **nonzero**, and its values
are imaginary on a basis in which the real size is the prescribed
Euclidean norm after a fixed change of coordinates. The Cartan and
coordinates may depend on \(j\). In the application these are the
parameters \(\nu_M+\lambda\) occurring in (3). The parameter description,
including nontriviality of the displacement, is an input.

There is one pair of compact type data at infinity containing every
\(g_p\). A single multiplier \(m\) on \(U\) has \(m(\nu)=1\) and modulus
strictly below one at every other infinitesimal character visible on
any \(g_p\) in either expansion. It has iterates \(h_{n,p}\) in \(U\)
starting at \(g_p\), with the integrated operator on each constituent
multiplied by its value of \(m\) at each step. For any coefficients
\(a\), `S.traceAt` at \(\chi\) is thus multiplied by \(m(\chi)^n\).
No compatibility of the chosen representatives of these iterates under
height twists is asserted.

For each \(j\in s\) the real size is unchanged along the family and
\(|m(\xi_j(p))|\leq 1\). The locus of equality has finite image by
some nonzero real linear functional on `L.A`. Thus it lies in a finite
union of parallel proper affine hyperplanes, and \(m(\xi_j(p))^n\)
tends to zero for almost every \(p\) for Euclidean volume. The null
set is allowed to depend on \(j\).
