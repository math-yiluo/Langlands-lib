# Computing split rank inside a split torus centralizer

`Langlands.GroupScheme.splitCentralizerRank` proves
`SplitCentralizerRankStatement`. Write $M=Z_G(i)$ for the given
representative of the centralizer of a homomorphism from a split torus.
It is connected reductive by `splitTorusCentralizerReductive`.

Choose a cocharacter $\chi$ through $i$ whose dynamic centralizer is $M$.
A maximal split torus $A$ of $G$ through $\chi$ has $Z_G(A)\subseteq M$.
In particular $A$ lifts to $M$, where it remains maximal split. Here the
closedness required for lifting follows from the dynamic description of
$M$. Applying the rank formula from maximal split torus conjugacy in both
groups gives the same rank, that of $A$.

If $G$ is quasi-split, `quasiSplitTorusCentralizerExistence` gives a
maximal split torus whose centralizer is a torus. Conjugacy transports
this representative to one for $Z_G(A)$. Its inclusion factors through
$M$ by the containment above. Pulling the centralizer back along the
monomorphism $M\to G$ shows that the factor represents $Z_M(A)$ on all
test schemes. Thus the split torus in $M$ has a torus centralizer, and
`IsSplitTorus.isQuasiSplit_of_torusCentralizer` gives quasi-splitness.
