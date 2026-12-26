# Proof of central equivalence for twisted Levi extensions

`Langlands.Endoscopy.MW.centralEquivalence` proves
`CentralEquivalenceStatement`, the central conjugacy calculation of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, pp. 60–61, in matrix coordinates.

## Fixed points

The chart identifies the Levi center in torus coordinates with the matrix
Levi center. Its action formula sends each fixed point to a matrix
commuting with all first coordinates in the Levi L-group. Conversely,
every element of the acting quotient lifts to the Weil group, and that
lift occurs as the second coordinate of a Levi L-group element. Applying
the action formula and cancelling the injective chart gives fixedness
upstairs. The twist formula then identifies the kernel of the difference
map with the part of this image commuting with the twist. On the fixed
subgroup, membership in the ambient center is likewise detected by the
chart since the chart maps the ambient center onto its matrix model and
is injective.

## Central parameters

Write \(A=Z(\widehat M)^\Gamma\), \(Z=Z(\widehat G)^\Gamma\), and
\(d(g)=g\widehat\theta(g)^{-1}\). Expanding the quotient by \(Z d(A)\)
shows that the classes of \(x,y\in A\) agree exactly when some \(g\in A\)
satisfies \(d(g)xy^{-1}\in Z\). Indeed, if \(x^{-1}y=z d(g)\), then
\(d(g)xy^{-1}=z^{-1}\), and the converse uses this same inverse.

In matrix coordinates \(s\widehat\theta^{-1}\) belongs to the Levi dual,
so it commutes with the twisted image of \(g\). Thus conjugating \(g\) by
\(s\) applies the based twist. The commutativity of the torus gives
\[
 g(xs)g^{-1}=(d(g)xy^{-1})(ys).
\]
Cancellation of \(ys\) turns the central condition on this conjugate
into the membership condition above.

## Subgroups and ellipticity

Suppose \(g\) is in the fixed Levi center and
\(g s_E g^{-1}=z s_F\) for \(z\) in the ambient center. Conjugation by
\(g\) maps the dual centralizer of \(s_E\) into that of \(s_F\) because
\(z\) commutes with every dual element. Continuity and preservation of
the identity give the inclusion for the identity components. The smaller
datum's subgroup is fixed pointwise by \((g,1)\), so the product formula
gives the inclusion for the endoscopic subgroups. Applying the same
argument with \(g^{-1}\) and \(z^{-1}\) gives equality. This proves the
equivalence criterion for each fixed Levi central element.

Finally, conjugating one endoscopic subgroup onto the other maps its dual
elements commuting with the whole subgroup into the corresponding set
for the other datum. Again the map preserves identity components. If an
image element there is ambient central, it commutes with the conjugator,
so it equals the original element. Applying the implication in both
directions proves invariance of ellipticity.
