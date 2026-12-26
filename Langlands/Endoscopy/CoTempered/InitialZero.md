# Two end terms at exponent zero

`InitialZeroStatement` gives the commutator used in
[`InitialCut.Full.rule`](InitialCut.md) before the degree cut. Its origin
is the projection of Tadić's formula at a self-dual cuspidal line, as in
AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Theorem C.1.1, Remark C.1.2 and Definition C.2.1,
printed pp. 166–167. The application is the removal of pairs of length
one in Lemma 7.2.2, pp. 122–124.

Fix a Jacquet table with Witt tower and finite induction at segment
index one, the index for exponent zero. Write $Y$ for the inducing
general linear model and $R$ for the reflected model. Assume that both
are irreducible and that $R$ is equivalent to $Y$.

`TableJacquetData.ZeroSeries` requires an upper Levi over each residual
label $\tau$, with unipotent radical a limit of compact subgroups and
admissible induction. The Jacquet module of this induction has a
composition series with the [middle factors](StarGeometricProjection.md)
from the lower Jacquet module and its inductions. The two end factors
are $Y\boxtimes\tau$ and $R\boxtimes\tau$. This explicitly assumes the
same residual label on the reflected end. Remark C.1.2 distinguishes
the full even orthogonal group, to which the formula applies, from the
special even orthogonal group, which needs a modification.

If $F$ and $I$ are the actual Jacquet and induction operators given by
the multiplicity counts, the conclusion is

$$F(Iv)=I(Fv)+2v$$

on the entire free commutative monoid of table labels. The series
and equivalence hypotheses supply the geometric information needed
for this conclusion.
