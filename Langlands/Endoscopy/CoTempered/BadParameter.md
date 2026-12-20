# The parameter of the GL representation removed in the good-parity reduction

The common contribution to the virtual differences in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120, can be computed from the removed Arthur blocks or from GL segments. `BadParameterStatement` matches the two presentations by expanding the weights on the Arthur factor.

Fix a multiset \(M\) of blocks represented by \(R\) and segment parameters \(A\). Assume `SegmentParameters.Twists`, so moving the midpoint from zero to \(j/2\) multiplies the segment character by \(|w|^{j/2}\) for every integer \(j\). Assume complete reducibility for the matrix actions of L-representations over the common field.

For each block \(b\) occurring in \(M\), `BlockParameters.String` identifies the character of \(R(b)\) with that of an Arthur representation given in tensor coordinates by the central segment parameter for a label \(\rho\) and length \(a\), tensored with the \(n\)-dimensional Arthur factor. It requires \(L(b)\) to be the string of segments of this label and length with midpoints
\[
 (n-1)/2,\ (n-3)/2,\ \ldots,\ -(n-1)/2 .
\]
Let \(d\) be the multiset union of these strings, counted with multiplicity. Given a GL model for \(d\) of degree \(k\), there exists an L-representation \(\beta\) of degree \(k\) realizing both the associated pieces of \(M\) and the segment pieces of \(d\). The GL model supplies the degree and enumeration. This assertion concerns the parameter of the given multisegment, without asserting that the model has a specified quotient.
