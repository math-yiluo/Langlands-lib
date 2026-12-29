# Local inversion of the neutral centralizer norm

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, pp. 34–35, use corresponding centralizer measures in the
regular matching identity. For the local study of its rows in I.4.11(i),
pp. 95–96, this module derives a geometric consequence of the precise
`LocalTransfer` data of [MatchingRows](MatchingRows.md).

Fix a `LocalMatching` over a nonarchimedean local field, a regular
auxiliary point \(\delta\) and a regular source point \(p\) in its
matching locus. Write \(d\) for the projection of \(\delta\).
`LocalMatching.NormLift` consists of an open partial homeomorphism
\(e\) from the rational neutral centralizer of \(p\) to that of \(d\),
defined at the identity and taking it to the identity. For any \(u,v\)
in its source, \((e(u)d,up)\) and \((e(v)d,vp)\) must have matching
diagrams with common conjugators. The data concern the diagram equations
and do not impose regularity on the translates.

`normLift` constructs this object. The neutral centralizer homomorphism
in `LocalTransfer` is continuous, open and injective on an open
neighborhood of the identity. Its restriction gives \(e\). In the
diagram at the original pair let \(t\) be the torus parameter, \(x,y\)
the conjugators and \(s\) the torus coordinate supplied for \(u\).
On the source side, writing \(i\) for the torus map and \(b\) for the
origin, the identity \(xux^{-1}=i(s)\) gives
\[
x^{-1}i(st)b\alpha(x)=u\,x^{-1}i(t)b\alpha(x)
\]
over the algebraic closure. The same calculation on the target uses
\(\xi(s)\) and \(e(u)\). Thus the parameter changes to \(st\) while
the conjugators stay fixed. Applying this twice gives the assertion
for \(u,v\). `NormLift.translate` expresses it using the inverse map
on the open target neighborhood.

In characteristic zero `NormData.model_of_strong_related` supplies
regularity whenever the translated target is strong and the translated
source is rational. For group schemes with affine structure maps and
source locally of finite type, `normClass` identifies the source with
a geometric conjugate of the regular witness for strongness. The
descent of regular models in `LeviClassDescent` then applies.
