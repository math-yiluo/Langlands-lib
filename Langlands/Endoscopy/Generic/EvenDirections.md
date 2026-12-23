# Principal conjugation in even orthogonal exponential coordinates

`EvenDirectionsStatement` gives the torus and phase calculation needed
for the ordinary Whittaker filtration in the even orthogonal case of
the generic packet comparison of AGIKMS, Appendices D.1 and D.3. It
uses the pinned character and opposite subgroup from `EvenDatum`.

Work over a nonarchimedean local field of characteristic zero with
rational form \(H^m\perp\langle 2,-2d\rangle\). Write \(l_i\) for
`EvenShift.level`. There is a homomorphism \(a:F^\times\to G\) such
that conjugation by \(a(t)\) multiplies the \((i,j)\) entry of every
ambient matrix by \(t^{2l_i}/t^{2l_j}\).

On a fixed neighborhood of zero in the matrix algebra let
\(g=\exp X\) belong to the group and put \(z=a(t)ga(t)^{-1}\).
For every \(t\), membership of \(z\) in `evenUnipotent` is equivalent
to vanishing of \(X_{ij}\) for \(l_j\le l_i\). Membership in
`evenOpposite` is equivalent to vanishing for \(l_i<l_j\). In the
unipotent case the scaled pinned character at \(z\) equals
\[
  \psi\left(t^{-2}c\sum_{i=0}^{m-1}
         X_{\mathrm{left}(i),\mathrm{next}(i)}\right).
\]
