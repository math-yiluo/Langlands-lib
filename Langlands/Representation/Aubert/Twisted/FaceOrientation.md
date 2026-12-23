# Component determinant of a signed face map

The action on the extended complex in AGIKMS, Appendix B, §§B.4–B.5,
uses the orientation of the removed roots. Here we compare this action
with the face construction in `General.FaceMap`. This is an internal
calculation for the induction comparison of Theorem B.2.3(5).

Let \(e\) embed the Levi root indices into the ambient indices, and
suppose \(be=ea\) for permutations \(a,b\) of the two sets.
`exteriorRoots e` is the complement \(U\) of the image. The permutation
\(b\) preserves \(U\) and takes the face \(U\cup e(s)\) to \(U\cup e(as)\).
`permuteCut` records the reindexing in a fixed degree.

Write \(o_b(t)\) for the sign of the bijection from the ordered set
\(t\) to its image and \(c_e(s)\) for the face coefficient.
`orientationSign_face` proves
\[
 o_b(U\cup e(s)) c_e(s) = o_b(U) o_a(s) c_e(as).
\]
For the empty cut this is immediate. In the insertion step we multiply
by the nonzero insertion sign and move it across the face coefficient
and the ambient orientation. This exposes the old cut, where the induction
hypothesis applies. Moving the resulting sign back through the face
coefficient for the permuted cut and through the Levi orientation completes
the induction. Neither ordering has to be preserved.

For two pairs of signed degrees in a complex linear category, suppose
the component maps on summands carry these orientation signs and the
unsigned squares commute. `faceMap_component` precomposes with each
Levi summand inclusion and applies the formula. The face map followed
by the ambient action equals the Levi action followed by the new face
map, multiplied by the single scalar \(o_b(U)\).
