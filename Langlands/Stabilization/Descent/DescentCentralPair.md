# The central pair at one place

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.6, p. 883, construct the second component of \(q_\infty\)
using two elements \(Y=y_{\rm MW}\) and \(X=i_v k_v\) with the same
boundary. Thus \(g=X^{-1}Y\) is fixed by the local Galois group.
`DescentCentralPairStatement` isolates the local construction in the
complex of centres, before pushing forward to the tori.

`DescentCover` records the equivariant maps on geometric points
\(\pi:S\to G\), \(b:B\hookrightarrow S\) and \(c:C\hookrightarrow G\).
Here \(S\) models \(G_{\rm SC}\), and \(b,c\) model the centre inclusions.
Their images are central, \(\pi^{-1}(c(C))=b(B)\),
\(\pi b=c\,D.g\), and \(c(C)\pi(S)=G\). The action on \(S\) has locally
constant orbit maps. In the complex `D` of `TwistedElliptic.TotalZero`
the first term is trivial, leaving \(B\xrightarrow{D.g} C\).

Write \(Y=c(z)\pi(y)\) and \(X=c(w)\pi(x)\). The assertion gives a unique
homomorphism from the fixed points of \(G\) to `D.H0` with the following
property for **every** such pair of decompositions with \(Y=Xg\).
There exists a continuous total cocycle \((1,\chi,z/w)\) satisfying
\[
 b(\chi(\sigma))=\sigma(x)x^{-1}y\sigma(y)^{-1},
\]
and each such cocycle represents the image of \(g\). This is the
predicate `DescentCover.IsPair` together with the class equality.
The homomorphism formulation follows from multiplying decompositions
of fixed points, for which \(y\sigma(y)^{-1}\) is central.

The orientation is determined by the displayed pair on p. 883.
Right multiplication of \(Y\) by a fixed element \(h\) replaces \(g\) by
\(gh\), hence multiplies the class by the image of \(h\) in this
convention. The statement concerns the local pair only. It does not
identify conventions for the global abelianization map, assert integrality
at almost all places, or take the adelic quotient.
