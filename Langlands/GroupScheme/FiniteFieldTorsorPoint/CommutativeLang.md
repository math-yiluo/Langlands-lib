# Lang surjectivity for a connected commutative group

Let \(k\) be a finite field of cardinality \(q\) and \(G\) a connected
commutative group scheme of finite type over \(k\). Write \(F\) for the
action of the \(q\)-power automorphism of \(\bar k\) on \(G(\bar k)\)
and \(\sigma=F^{-1}\) for geometric Frobenius.
`Langlands.GroupScheme.GaloisPoint.CommutativeLangStatement` asserts that
for every \(a\in G(\bar k)\) there is an \(h\in G(\bar k)\) with
\[
                     a=h\,(\sigma h)^{-1}.
\]
This file states the result and gives no proof.

`geometricFrobeniusOnPoints` uses `FiniteField.geometricFrobenius`
through the coefficient action of `Langlands.GroupScheme.GaloisPointDescent`.
The points in `affinePoints` are maps from \(\operatorname{Spec}\bar k\)
over \(\operatorname{Spec} k\). Only the test scheme has to be affine.
The hypotheses `LocallyOfFiniteType` and `QuasiCompact` together express
finite type. There is no smoothness assumption.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.12, p. 139,
uses Lang's theorem on the neutral component in the counting argument
of §8.1.6, pp. 137–138. The formula above uses the convention for
changing a twist by \(h\). Indeed, substituting \(h=F(g)\) gives
\(F(g)g^{-1}=g^{-1}F(g)\) by commutativity, and \(F\) permutes the
geometric points. This explains the equivalence with the arithmetic
Frobenius version of the Lang map.
