# Changes of representatives over an extension field

Let \(K/F\) be an extension of fields of characteristic zero, with a
[closure map](../LocalProduct.md) \(c\). Fix a
[scheme of changes of representatives](PureTransport.md) \(P\)
for two global cocycles \(p,q\). Here `Related` means the restrictions
of \(p,q\) are cohomologous in the simply connected group. In terms of
the geometric point \(z\) giving the change, the condition reads

\[
 z\,c^*p_{c.\mathrm{res}(\sigma)}
     = c^*q_{c.\mathrm{res}(\sigma)}\,\sigma z .
\]

`point_of_related` uses this equation to construct a \(K\)-point of
the parameter scheme. The geometric point with coordinate \(z\)
is fixed by every \(K\)-automorphism of the algebraic closure, by
naturality and the coordinate transition law. Apply
[fixed coefficient descent](../../../AlgebraicGeometry/PointTopology/FixedCoefficientDescentProof.md)
to \(\bar K/K\), with the automorphisms viewed as \(F\)-algebra maps.

For a \(K\)-point \(t\), a `Lift` is a point over \(\bar F\) inducing
the same point over \(\bar K\) as \(t\). Existence of a lift is an
additional condition. Its coordinate over \(\bar F\) defines `change`.
After applying \(c\), the coordinate agrees with that of \(t\).
The transition law and equivariance of \(c\) now show that the
[adjusted](PureFamilyChange.md) cocycle restricts to the actual values
of \(q\) under \(c\). In particular `matches_adjust` carries a
[matching relation](PureFamilyLocalization.md) for \(q\) to one
for the adjusted \(p\).

The auxiliary cancellation lemma `embed_injective` uses faithful
flatness of the induced field extension of algebraic closures.
