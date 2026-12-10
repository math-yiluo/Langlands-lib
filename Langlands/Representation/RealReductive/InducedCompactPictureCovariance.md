# Right covariance of the normalized induction kernel

Let \(K\) be the maximal compact subgroup, \(M\) the zero Levi subgroup, and
\(P_0=MAN\cap{}^0G\) the inducing slice. For a finite-dimensional inducing
representation \(\delta\), `ParabolicPair.inducedCompactPictureKernelIntegrand`
is the continuous operator-valued function on \(P_0\) given by

\[
s\longmapsto f(k s k'^{-1})\,\rho_{\delta,\nu}(s).
\]

It has compact support because the slice is closed and the translated test
function has compact support. The multiplication homeomorphism of the Levi
slice and the nilradical identifies its Haar integral with the kernel in
`InducedCompactPictureKernel`.

The right covariance theorem gives
\(B_f(k,k'm)=B_f(k,k')\circ\delta(m)\) for \(m\in K\cap M\).
The modular character of \(P_0\) is trivial on its compact subgroup \(K\cap M\),
so the right translation \(s\mapsto sm\) preserves the slice Haar measure.
Under that substitution the test-function argument is unchanged and the
inducing representation contributes \(\delta(m)\) on the right. Bounded
composition commutes with the Bochner integral.
