# The integral torsion coordinate of the diagram

`DiagramTorsionCoordinateStatement` expresses the lift following (2) in
Waldspurger, *L’endoscopie tordue n’est pas si tordue*, 15 May 2006
manuscript, §5.9(ii), p. 70. The weighted paper cites this lemma as
[9], 5.7(ii). The conventions for the twisted unit and the central cocycle are in
§4.4, pp. 48–49. The transform \(\nu\) is the coordinate used in *À propos
du lemme fondamental pondéré tordu*, §5.2, p. 147.

Use the notation of [the two rational tori](DiagramUnramifiedTori.md).
Write \(p\) for the residue characteristic and \(K\) for the separable
closure. A `DiagramCentralCocycle` is a locally constant Galois cocycle
\(z\) in \(T(K)\), trivial on inertia and taking values of order prime
to \(p\). Its images in \(G(K)\) and via \(\xi\) in \(H(K)\) are required
to be central. Denote them by \(z_G\) and \(z_H\). The predicates
`Rational` and `RationalH` use the equations
\[
  \sigma(x)=z_G(\sigma)x,\qquad
  \sigma(\epsilon)=z_H(\sigma)\epsilon.
\]
The inverse in the twisted Galois action accounts for the positive sign
of the cocycle in these fixed point equations.

Suppose the second equation holds. For **each** integral pair at
\(\epsilon\), with \(e\in B(K)\) its specified preimage, there is a
`DiagramTorsionPoint`. It gives an unramified integral \(\rho\in S(K)\)
of order prime to \(p\) such that \(\pi(\rho)=e\) and \(s(\rho)\) satisfies
the first equation. Its transform \(\nu=c(\rho)\) is an unramified integral
point of \(T\) of order prime to \(p\) and \(\xi(\nu)=d(e)\). Here \(c,d\)
act on geometric points by the two conjugations.

For any other unramified integral coordinate \(x\) satisfying the first
equation, \(s(\rho)x^{-1}\) comes from an integral **rational** point of
\(G\). This last assertion places the lift in the twisted hyperspecial
coset once a rational origin with coordinate \(x\) is specified. It does
not require such a choice to construct \(\rho\).
