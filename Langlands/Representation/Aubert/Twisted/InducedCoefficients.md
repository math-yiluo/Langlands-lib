# Exchanged summands of the inducing representation

This is an internal reduction for disconnected Levi subgroups in the setting of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§6.1, 6.3 and Appendix B.3. It treats a parabolic $P$ which
contains the outside involution $\epsilon$ of $G$. Let $K$ be the open subgroup of
index two. Even though $PK=G$, a second type of exchanged pair can occur if the
inducing representation splits on restriction.

`CoefficientPair` specifies a model of one summand of the restricted coefficient on
$P\cap K$ by an inclusion $i$ and retraction $r$. The hypothesis on $p=ir$ is
$$p+\sigma(\epsilon)p\sigma(\epsilon)=1.$$
`leviPair` constructs these data from an exchanged pair `SupportModel` on the Levi
when the parabolic projection sends $P\cap K$ into the connected Levi and
$\epsilon$ to its chosen outside involution. Inflate along the projection and twist
by the normalization character. Both maps still intertwine, and the character
enters twice in the second term. Its value at $\epsilon$ squares to one.

In `CoefficientPair.induced`, restrict functions by `stableModel` and apply $r$
pointwise. In the other direction apply $i$ pointwise and use the inverse of the
restriction isomorphism. Their retraction identity is pointwise. For the sum of
the two projections, `stableModel_epsilon` expresses each outside translation by
$\sigma(\epsilon)$ on values and conjugation on arguments. Two conjugations cancel
and the coefficient identity gives the sum. The resulting `SupportModel` can thus
be used with `SupportModel.compare` to extend a comparison on the induction from
the first coefficient. This does not require the parabolic to lie in $K$.

The input is the actual exchanged splitting on the coefficient. Reducibility by
itself is not used as a substitute for that splitting.
