# Components of the fixed torus in a matching diagram

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, uses \(I_\eta=Z_M^\theta M_\eta\) to index transporters and
the full centralizer of a strongly regular element in the multiplicity.
The geometric component calculation is in *L’endoscopie tordue n’est pas
si tordue* (15 May 2006), §3.1, p. 25, proof of (1) and assertion (2).
`DiagramTorusComponentsStatement` applies that calculation in the
coordinates of `DiagramUnramified` with a pinned reference automorphism.

Write \(S\) for the image of the ambient diagram torus, \(W\) for the
image of its neutral fixed torus and \(C\) for the fixed center of the
ambient group. All groups here consist of geometric points. Put
\(\eta=\texttt{T.base}\) and \(N=\texttt{T.N}\), the image of its
connected centralizer. The first assertion is
\[
 S\cap Z_M(\eta)=C W.
\]
In reference position the automorphism permutes the simple roots.
Consequently the fixed points of the adjoint torus are connected. More
explicitly, one can represent the image of a fixed point by a norm.
For a period \(m\) of the automorphism and each orbit of \(d\) simple
roots, prescribe the value on one root to be an \((m/d)\)-th root of the
common value and set the remaining values to one. These prescriptions
lift to the torus over the algebraically closed field by independence of
the simple roots. The norm lies in the neutral fixed torus and has the
desired simple root values. The difference is central and fixed.

For \(\delta=s(a)\eta\) with \(a\) any point of the diagram torus,
assume the full geometric centralizer of \(\delta\) is commutative.
It contains \(W\), so lies in its centralizer \(S\). On \(S\) the fixed
equation is unchanged by \(s(a)\). Thus \(Z_M(\delta)=CW\le I_\eta\).
Its intersection with \(N\) is exactly \(W\) by maximality of \(W\) in
the connected reductive centralizer of \(\eta\). This subgroup has finite
index in \(Z_M(\delta)\) and admits roots of every positive order, as
expressed by `IsGeometricTorusPart`.

Finally suppose \(s(a)=\exp(z)\) for an equivariant map on the orbit of
\(z\), injective on a set containing the orbit. Elements of \(N\) already
centralize \(\eta\), so they centralize \(\delta\) exactly when they fix
\(z\). This identifies the stabilizer in \(N\) with \(W\) and gives its
`HasAllRoots` property.
