# Real determinant distributions on holomorphic families of tests

Let \(\Phi(u,X)\) be a continuous family on \(\mathbb C\times M_n(\mathbb R)\), smooth and supported in a common compact set as a function of \(X\), and entire as a function of \(u\). For \(n>0\) and \(e\in\{0,1\}\), `realDeterminantTestFamily` gives a jointly entire continuation of

\[
\left(\prod_{j=1}^{n}\Gamma_{\mathbb R}(z+j+e)^{-1}\right)
\int_{M_n(\mathbb R)} \Phi(u,X)\,\operatorname{sgn}(\det X)^e\,|\det X|^z\,dX .
\]

The equality holds on \(\operatorname{Re}z>0\) for any additive Haar measure \(dX\). The weight is defined to be zero on singular matrices. On that half-plane, the norm of the integrand is \(\lVert\Phi(u,X)\rVert|\det X|^{\operatorname{Re}z}\), including at singular matrices. The resulting continuity and the common support give joint holomorphy of the integral by `differentiableOn_integral_of_commonCompactSupport`. Each fixed \(u\) gives a Schwartz test, so `realDeterminantContinuation` provides its entire spectral slice. The proof uses `differentiable_of_entireSlices` to obtain the joint continuation.

`realDeterminantExponentialTestFamily` specializes to \(\Phi_0(X)\exp(uL(X))\) for a smooth compactly supported \(\Phi_0\) and a smooth \(L\). With \(L\) the logarithm of a smooth positive function, this gives the spectral powers that occur in the local determinant integrals of G. I. Olshanskii, *Intertwining operators for representations of the group GL(n) over a locally compact field*, Mathematics of the USSR-Sbornik **22** (1974), §5.5.
