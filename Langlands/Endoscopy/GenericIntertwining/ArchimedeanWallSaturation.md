# A meromorphic family on whole wall fibers

For a continuation \(a\) with regular domain \(U\), write
\(\pi(\nu)=\nu(H)\). The set `a.wallDomain H` is
\[
  U_H=\pi^{-1}(\pi(U)).
\]
Every point of this set has a neighborhood which translates into \(U\)
by an element of \(\ker\pi\). Thus \(U_H\) is open. It is dense since
it contains \(U\).

Suppose the inducing representation is unitary and the height image
lies in \(\mathbb R H\). `a.saturatedValue` takes a representative
\(s\in U\) of the fiber of \(\nu\in U_H\) and applies `a.onFiber` to
obtain a continuous intertwiner at \(\nu\). The value off \(U_H\) is
set to zero. `inPicture_saturatedValue` shows that **any** regular
representative gives the same operator in fixed pictures.
`saturatedValue_eq` recovers the original operator on \(U\), which
includes the entire interior of the convergence region of the scalar
weight. `realizes_saturatedValue` therefore gives the Weyl integral on
that interior.

In the translated neighborhoods, each scalar test is the original test
composed with a translation. This gives holomorphy on \(U_H\).
`IsMeromorphicOn.enlarge_scalar` extends the original local denominator
identities by continuity from the dense set \(U\). This proves
meromorphy on the enlarged domain both for Hilbert tests and for
continuous linear functionals in the smooth topology, on every smooth
input. `saturatedFamily` records the family for use in operator products.

For an admissible complex curve \(p\), the exhaustion places \(p(u)\)
in \(U\) throughout a punctured neighborhood of any given \(z\).
`saturatedValue_along` compares this curve with a parameterization
\(r(t)\) whenever \(p(\pi'(t))(H)=r(t)(H)\). It gives equality of the
fixed pictures simultaneously for all \(t\) above each such \(u\)
under \(\pi'\). No regularity at the center of the punctured
neighborhood is needed.
