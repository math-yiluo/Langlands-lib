# Twists on a stack and on its coarse scheme

This is the passage to geometric classes for the counting side of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§8.1.2–6, pp. 136–138,
with the extension degrees used on p. 140.

Let \(D\) be a Deligne–Mumford stack over a finite field \(k\). The
predicate `IsDMWithQuasiCompactDiagonal` requires that for every pair
of objects over a test scheme, the space of isomorphisms between them
be represented by an algebraic space quasi-compact over that scheme.
Suppose \(\pi\) exhibits a scheme \(X\) as a coarse space for \(D\)
in the sense of `IsCoarseSpace`. In particular it is a natural map
from the presheaf of isomorphism classes, bijective on geometric points.

Take a commutative group scheme \(G\) acting on \(X\). Write
\(P=G(\bar k)\) and \(\sigma\) for geometric Frobenius. The data of
`GeometricStackAction` consist of a weak action of \(P\) on a category
identified by an equivalence with \(D(\bar k)\), compatibility with the
action on the coarse points, and equivariant Frobenius functors in
all degrees. In degree \(n\) the functor is equivariant relative to
\(\sigma^n\) and its restriction to the fibre is identified with
`stackFrobenius`. This is pullback in \(D\) along the map of test
schemes induced by the \(n\)-th power of geometric Frobenius on
\(\bar k\). The datum is specified separately for each power. The
comparison uses no compatibility between the different powers.

`Twists` in degree \(n\) is the groupoid of fixed objects of Frobenius
on the transporter category. An object includes the isomorphism from
the translate by \(p\) of the Frobenius image to the original object.
For a character \(\chi:P\to K^\times\) invariant under \(\sigma\), the
weight is \(\chi(p)\). The lemma `invariantPower` gives invariance under
\(\sigma^n\) by induction.

`DMComparisonStatement` asserts that whenever the coarse twist groupoid
in positive degree \(n\) is finite, so is `Twists` in that degree, and
for every such character over a field of characteristic zero
\[
 \sum_{[z]}\frac{\chi(p_z)}{|\operatorname{Aut}(z)|}
 =\sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|}.
\]
On the right \(x\in X(\bar k)\) and \(p\sigma^n x=x\). On the left
all stack arrows enter the automorphism order. This is an equality of
masses and does not assert bijectivity on twisted isomorphism classes.

The geometric clause of the coarse space property identifies the
classes of the fibre with \(X(\bar k)\). Naturality for the map of
test schemes above identifies the induced Frobenius on those classes.
`GeometricInertiaStatement` supplies finiteness of automorphisms and
`TransporterMassStatement` gives the categorical comparison.
