# The integration subgroup at a common wall

This is a rational point calculation for induction by stages in AGIKMS v3, §§2.1–2.3. Let \(t,e\) be consecutive signed positions with the block pairings of `RationalWeyl.BlockPairings`. Write \(W=bt+ae\) for their common wall with \(a,b>0\), \(L_W\) for its centralizer, and \(N_x\) for the contracting subgroup of the cocharacter \(x\). The theorem `BlockPairings.wall_radicals` proves
\[
 N_t\cap N_e=N_W,\qquad N_e\cap N_{-t}=L_W\cap N_e,\qquad
 N_t\cap N_{-e}=L_W\cap N_t.
\]
All are equalities of subgroups of the ambient rational points, in the common torus frame.

For the first equality, the positive roots of the wall are exactly the common positive roots. This gives one inclusion by the unipotent intersection criterion. Both reverse inclusions follow from nested parabolic decomposition.

For the second equality, on the wall centralizer adding \(W\) to \(-bt\) leaves the conjugation orbit unchanged. The result is \(ae\), and positive integral multiples preserve contraction. Conversely factor an element of \(N_e\cap N_{-t}\) into its inner and outer radical factors. The inner factor belongs to \(N_{-t}\) by the orbit argument, so the outer factor belongs to \(N_{-t}\) as well. It is also in \(N_W\subset N_t\) and must be trivial by the opposite intersection theorem. Interchanging the two positions gives the third equality. The subgroup calculation alone does not specify a Haar normalization.

`BlockPairings.innerCoordinates` implements the second equality as a continuous group isomorphism. In one direction the subgroup is viewed inside the target radical, in the other inside the wall Levi. Both maps keep the underlying rational point fixed and are continuous for the subtype topologies.
