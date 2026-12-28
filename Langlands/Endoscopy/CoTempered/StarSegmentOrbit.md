# A surviving double coset for segment induction

Use the support filtration `TableLevi.segmentSeries` of $r_P i_L(S\boxtimes b)$. The ranks of the general linear factors in $L$ and $P$ are independent. For a representative $w$, `SegmentOrbit` records the following geometry.

* In the target Levi the intersection is a semidirect product $I=A U$ corresponding to the whole outside GL factor times a residual parabolic $N.P$. The target radical maps isomorphically to the residual radical.
* The source normalizing subgroup $C$ and radical $D$ lie in the inducing Levi. Conjugation by $w^{-1}$ identifies $A$ with $C$. The fields specify the projection, radical inclusions, compactness, compact subgroup limit and modulus identity of the geometric lemma.

`StarSegmentOrbitStatement` takes a representation $W$ of the product parabolic. Assume that the normalized source Jacquet module along $D$, pulled back along the projection to $A$ followed by conjugation, agrees on $I$ with $W$ in the product coordinates. Then the corresponding support grade is the smooth induction of $W$ twisted by the residual half modulus, expressed in the target Levi coordinates. The ambient group is sigma compact and the statement requires induction topology and radical limits for both parabolics.

This is a derived form of the geometric lemma for use in AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. The geometry and the source coefficient comparison are hypotheses.
