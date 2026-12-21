# Changing the endoscopic projection in a diagram

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.2,
p. 149, changes the projection while keeping the endoscopic cocycle
and its twisted variety. `DiagramWeylQuotientStatement` gives this
comparison for a [geometric Weyl move](DiagramIntegralWeyl.md) in
an unramified diagram.

Write \(w,w'\) for the automorphisms of the two reference tori
\(T,U\), and \(c:S\to T,\ d:B\to U\) for the original geometric
identifications. `projection`, `source` and `target` are respectively
\[
 \xi'=(w')^{-1}\circ\xi\circ w^{-1},\qquad
 c'=w\circ c,\qquad d'=(w')^{-1}\circ d .
\]
Thus \((d')^{-1}\circ\xi'\circ c'\) is the base change of the
same rational map \(\pi:S\to B\), and \(c'\) intertwines the
same two twists.

`Compatible` also asserts that \(\xi'\) is surjective on geometric
points with kernel \((1-\theta)T\), commutes with inertia, satisfies
the [two Weyl comparisons](DiagramWeylCorrection.md), and agrees with
\(\xi\) at every value of the central cocycle. It therefore gives
new reference data on the original groups and integral models.
`Compatible.central` uses the original cocycle in those data. The
two predicates `RationalH` agree on every geometric endoscopic point.

For the quotient calculation one uses that \(w\) is induced by
a fixed-group element, so it commutes with the twist. The two actions
can be realized by unramified elements for the inertia comparison.
On geometric points one may write \(\xi'=\xi\circ r\) with \(r\)
in the fixed-group Weyl group by lifting \((w')^{-1}\).
The Frobenius correction \(w_1\) then becomes
\(r^{-1}w_1\sigma(r)\) and the lift \(w_2\) of an endoscopic
normalizer action becomes \(r^{-1}w_2r\). Finally the centrality of
both cocycle images makes the two normalizer actions trivial on the
respective values.
