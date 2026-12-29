# Transfer of tests through a central covering

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.1, pp. 343–346, introduce two maps on functions before
passing to orbital integral quotients. `CoverTestsLaws` concerns this
first step. Almost compact support uses the uniform level and the
height slices of II.1.6, pp. 197–198.

`CentralCoverChart G S` records the local hypotheses on rational
points, with \(S=G^\star\). The homomorphism on the star factor is
a morphism of group schemes. Write \(Z\) for the subgroup of central
points in \(G(F)\) and \(q^\flat(z,x)=zq(x)\). This map is open and
recovers \(x\) uniquely on \(Z\times V^\star\). The open neighborhood
\(V^\star\) contains one and its image under \(q\) is conjugation
invariant. The central subgroup has compact fibers for the ambient
height. These are chart hypotheses. The statement does not derive
them from the algebraic exact sequence on p. 343.

Let \(V=q^\flat(Z\times V^\star)\). The character \(\omega\) on
\(G(F)\) is trivial on the full image of \(q^\flat\). For a finite
set \(U\) of representatives of
\(q^\flat(G^\flat(F))\backslash G(F)\), the first complex linear map
takes compact locally constant tests supported in \(V\) to such tests
supported in \(V^\star\), with value
\[
 \iota_{G^\star,G}(f)(x)=
 |U|^{-1}\sum_{u\in U}\omega(u)f(u^{-1}q(x)u)
 \qquad(x\in V^\star).
\]
The printed representative line on p. 344 displays \(G^\star\).
Here the quotient uses the full image including \(Z\), as in the
factorization of \(U\) in the proof on p. 345 and the finite group
acting on distributions on p. 346. The choice of representatives is
retained on functions.

The opposite complex linear map takes a compact test \(\varphi\)
supported in \(V^\star\) to the almost compact test vanishing outside
\(V\) and satisfying
\[
 \iota_{G,G^\star}(\varphi)(zq(x))=\varphi(x)
 \quad(z\in Z,\ x\in V^\star).
\]
Each pointwise prescription determines its map uniquely. The only
averaging factor is \(1/|U|\). No Haar measure or orbital discriminant
is used in either prescription.
