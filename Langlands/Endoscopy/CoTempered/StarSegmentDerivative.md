# The derivative relation for a positive segment exponent

`StarSegmentDerivativeStatement` concerns a segment of positive general linear rank $n$ with $d\ge 2$. The table has `SegAttached`, so the segment model $Y$ is a determinant twist of an irreducible unitarizable supercuspidal representation by the real exponent $s=(d-1)/2$. For a field automorphism $c$ continuous in both directions, the reflected model is the pullback of $Y$ by applying $c$ entrywise and then taking inverse transpose. This includes the identity and the quadratic conjugation used in the different classical families.

Assume `Tower`, `FiniteInduction` at this segment, and `GeometricSeries` with this reflected model. In particular the latter supplies composition series before projection, admissibility for the selected upper inductions and a compact subgroup condition on their radicals. For every Levi of rank $n$ in the table assume `LiftConditions`, which includes unimodularity of the radical and admissibility of the normalized Jacquet modules of the irreducible models.

For any table of actual Jacquet counts, write $F$ for its operator at this segment. There exists an operator $I$ counting actual normalized induction with the same segment such that

$$
 F(Iv)=I(Fv)+v.
$$

If $F$ is nonzero on a basis column $p$, some class $q$ occurs in that derivative and $p$ occurs in $I(q)$. These are the two clauses of `CuspidalDerivative`.

This derives a derivative input for §7 from the form of the geometric series motivated by AGIKMS (arXiv 2410.13504v3, Theorem C.1.1 and Remark C.1.2, pp. 166–167, Definition C.2.1 and Lemma C.2.2, pp. 167–168). The statement uses the supplied series and makes no assertion of its existence for arbitrary groups. At $d=1$ the exponent vanishes and this argument does not separate the two end terms.
