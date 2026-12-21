# Containment of the Levi of an elliptic row

Consider two [twisted Levi charts](LeviCoordinates.md) with underlying
inclusions \(i:M\to G\) and \(j:N\to G\). Let \(q\) be a point strongly
regular in the first Levi and in the ambient twisted space. Use the
cocharacter condition `EllipticAt` in \(M\). It says that every
\(F\)-cocharacter of \(M\) fixed by the twisted adjoint at \(q\) is
central in \(M\).

Suppose conjugation by \(g\in G(F)\), in the convention \(x\mapsto
g^{-1}xg\), takes the ambient image of \(q\) into the second twisted
Levi. `LeviCoordinates.factor_of_elliptic` gives an \(F\)-group scheme
morphism \(a:M\to N\) with
\[
  j\circ a=\operatorname{Int}(g^{-1})\circ i .
\]
For a [source Levi](LocalCoordinates.md) over a nonarchimedean local
field, if the two charts are the same,
`SourceLevi.mem_normalizer_of_elliptic` puts \(g\) in the
[twisted rational normalizer](RationalNormalizer.md).

This is a group version of the elliptic containment argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.2, pp. 77–78. It uses the cocharacter condition directly.
It does not assert that a given collection of further Levis detects
all failures of this condition.

## Proof

Take any cocharacter fixed by the ambient point. Its image lies in the
full fixed subgroup, which [lies in the first Levi](NestedLevi.md) by
strong regularity. The cocharacter therefore factors through \(i\).
Monicity and the adjoint square show that the factor is fixed by the
original point in \(M\). By ellipticity it is central. Functoriality of
dynamic centralizers now puts \(i(M)\) in the ambient centralizer of
the cocharacter on every test scheme (`le_centralizer_of_elliptic`).

Choose the [invariant defining cocharacter](LeviCentralizer.md) of the
second Levi. It is central in \(N\) and fixed by the Levi twist, hence
fixed by the twisted adjoint at the conjugate point. Transport it back
by \(\operatorname{Int}(g)\) and apply the previous paragraph. Transport
of centralizers in the opposite direction gives the desired
factorization because the original cocharacter has centralizer \(j(N)\).

For a return to the first chart, \(a\) is a closed immersion since its
composite with \(i\) is one. A closed immersion endomorphism of the
Noetherian affine scheme \(M\) is an isomorphism. Express each twisted
Levi point as a left translate of the initial point to see that the
factorization carries the whole twisted Levi into itself. The inverse
factorization at the conjugate point proves the reverse inclusion.
