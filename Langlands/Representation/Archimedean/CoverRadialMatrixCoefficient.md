# Radial matrix coefficient identities on a finite central cover

`coverMatrixCoefficient` is the Hilbert matrix coefficient
\(B_g(u,v)=\langle u,\pi(g)v\rangle\) on the compact-finite smooth vectors.
It is a complex linear map in \(v\). The lifted exponential derivative
gives `hasDerivAt_coverMatrixCoefficient` along any real Lie direction.

Write \(D_X\) for the action of \(1\otimes X\). The identity
`coverMatrixCoefficient_lie_eq_neg` differentiates at zero the
unitarity identity for the curves
\(\pi(\exp(t\,\operatorname{Ad}(p(g))X))u\) and
\(\pi(g)\pi(\exp(tX))v\), with exponentials lifted to the cover.
It gives \(B_g(u,D_Xv)=-B_g(D_{\operatorname{Ad}(p(g))X}u,v)\).

For \([H,X]=\mu X\), conjugation by the exponential of \(tH\)
scales \(X\) by \(c=e^{t\mu}\). When \(H^\dagger=H\), the conjugation
scales \(X^\dagger\) by \(c^{-1}\). Applying the transport identity to
both eigenvectors and subtracting gives
\[
(1-c^2)B_g(u,D_Xv)
=-c\,B_g(D_{X-X^\dagger}u,v)-c^2 B_g(u,D_{X-X^\dagger}v).
\]
This identity is the compact-direction step of the radial matrix
coefficient argument. It follows from lifted conjugation and
differentiation of the unitary action.
