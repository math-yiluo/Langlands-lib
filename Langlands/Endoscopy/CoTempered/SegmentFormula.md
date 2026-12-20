# From tensor coordinates to segment characters

`SegmentFormulaStatement` supplies the segment character identities used in the virtual difference calculation of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120. It is an auxiliary implication from explicit parameter coordinates.

Fix a standard module system, a Weil representation \(W_b\) for each label \(b\), an L-representation \(A_s\) for each segment \(s\), and a Weil action \(c\) given by a quadratic lift or the identity. `SegmentCoordinates` requires two properties.

* For every segment \(s=(b,j,a)\) of midpoint \(j/2\) and length \(a\), the matrix of \(A_s(w,d)\) in the product basis is \(|w|^{j/2}W_b(w)\otimes\operatorname{Sym}^{a-1}(d)\). The symmetric power uses `GlobalGL.arthurEntry` on the Deligne factor.
* The trace of \(W_{S.\mathrm{dual}(b)}(w)\) equals the trace of \(W_b(c(w)^{-1})\).

Under these assumptions the given assignment \(s\mapsto A_s\) defines `SegmentParameters`. In particular, for negative midpoint the opposite segment has the character of the conjugate dual. The assignment also satisfies `SegmentParameters.Twists` for every integer \(j\), so its character at midpoint \(j/2\) is the character of the segment of the same label and length at midpoint zero multiplied by \(|w|^{j/2}\).
