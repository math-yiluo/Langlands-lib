# Proof of the reverse matrix construction

`Langlands.Endoscopy.MW.reverseLevi` proves `ReverseLeviStatement`.
Write \(C\) for the subgroup of the endoscopic Levi, \(T\) for its
connected fixed center and \(R\) for the ambient L-group centralizer of
\(T\), as in I.3.4 of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, pp. 62–63.

## The two commutants

The parameter \(s\) differs from the original twist by left multiplication
by a dual element. Thus it normalizes the L-group in both directions.
It centralizes \(T\) since every element of the endoscopic dual commutes
with \(s\). Multiplying by \((s,1)^{-1}\) on the right therefore carries
the twisted commutation condition to the ordinary one. Membership in the
corresponding ambient spaces is equivalent because the ratio of the two
twist representatives lies in the dual group.

All elements of \(C\) commute with \(T\), so the section over the Weil
group also lands in \(R\). For any \(x\in\mathcal G'\) take the section
value \(m\in C\) with the same projection. Then \(xm^{-1}\) lies in the
endoscopic dual, which gives the product formula. If \(x\in R\) as well,
then \(xm^{-1}\) also centralizes \(T\), and the defining property of the
input Levi puts it in \(C\). This proves the intersection formula.

## The restricted datum

Suppose the dual kernel of \(R\) is connected. Stability under conjugation
by \((s,1)\) and its inverse gives a twisted matrix subgroup with group
\(R\). The identity component of its jointly fixed center equals \(T\).
Indeed \(T\) lies in this center by the defining commutation relations.
In the other direction, that identity component belongs to the connected
centralizer of \(s\) in the ambient dual, hence to the endoscopic dual.
Intersecting with \(R\) places it in the dual of \(C\), and its elements
commute with \(C\). Connectedness gives the inclusion in \(T\). Taking
centralizers recovers the dual kernel of \(R\).

The same connected component argument puts the connected centralizer of
\(s\) in the dual kernel of \(R\) inside the dual of \(C\). The reverse
inclusion follows from connectedness of the dual of \(C\). Closedness of
\(C\) in \(R\) follows by pulling back the closed endoscopic subgroup along
the inclusion of \(R\) and using the intersection formula. The ambient
dual center lies in the center of the dual kernel of \(R\), so the cocycle,
its cohomology witness and the conjugation formula restrict. Together with
the given section this constructs the datum. Its connected fixed center is
contained in \(T\), hence is central in the dual kernel of \(R\), proving
ellipticity.
