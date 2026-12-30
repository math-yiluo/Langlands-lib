# Gluing the reduction from stable opens

`Langlands.IndSchemePresentation.reduction` proves `ReductionStatement`.
For a sequential ind-scheme over an algebraically closed field $K$ with
finite type stages and bounded open neighborhoods, the union of the stage
reductions on affine tests is represented by a reduced scheme locally of
finite type over $K$.

The motivation is the last assertion of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 3.2.1 (p. 40), about the reduction of
an affine Springer fibre. Applying this general criterion to a particular
fibre requires a presentation and a proof of the boundedness hypothesis.

## Finding stable opens

`Reduction.stableOpens` uses the final topology on $F(K)$. Write $S_n$
for the image of $X_n(K)$ in $F(K)$. For each pair $n,m$,
`geometricTopology_spec` gives an open $U_{n,m}$ in $X_m$ whose $K$-points
are the preimage of the interior of $S_n$. Inclusions among these opens
and inclusions of an open into a closed subset can be checked on
$K$-points. Indeed, a nonempty locally closed difference would contain a
closed point by the Jacobson property, and each closed point is rational
since $K$ is algebraically closed.

The transition $X_n\to X_{n+1}$ carries $U_{n,n}$ onto $U_{n,n+1}$.
Indeed, the latter open lies in the closed image of the transition since
$\operatorname{int}(S_n)\subseteq S_n$ and the stage points inject into
$F(K)$. Its preimage is $U_{n,n}$ by compatibility of the point maps.
Monotonicity of interiors gives $U_{n,n+1}\subseteq U_{n+1,n+1}$.
These are the open image and inclusion properties for the diagonal
sequence $U_{n,n}$.

For each $n$, a bounded open neighborhood of $S_n$ gives some $m\ge n$
with $S_n\subseteq\operatorname{int}(S_m)$, increasing $m$ if necessary.
Thus the image of $X_n$ lies in $U_{m,m}$ on underlying spaces. This
holds for every map $X_n\to X_m$ preserving the given points on all
affine tests, by checking the preimage of $U_{m,m}$ on $K$-points.

## Gluing over the ground field

`Reduction.ofStableOpens` takes the open image, inclusion and eventual
containment properties as hypotheses along with finite type of the stages.
This step works over any field, so it also applies to opens constructed by
descent. Write $U_n$ for the supplied opens.

Let $V_n$ be the reduction of $U_n$, formed using the vanishing ideal of
the entire open. A map from a reduced scheme whose image lies in an
immersion lifts through that immersion. The proof factors the immersion
into a closed immersion followed by an open immersion and uses
`BoundedNeighborhoods.lift_closed` for the closed part. This also shows
that an immersion into a reduced target with open image is an open
immersion, by lifting the inclusion of its open image. Consequently the
maps $V_n\to V_{n+1}$ exist and are open immersions.

The sequence is locally directed because the indices are totally ordered
and the transition maps inject on points. Mathlib's scheme colimit for
such diagrams gives the union with its open cover by $V_n$. The structure
morphisms glue, and this cover verifies reducedness and local finite type.

## Identifying the functor on affine tests

Quasi-compactness places the image of any affine test in a single chart.
Comparing two factorizations in the chart of larger index proves that
their maps to the union agree exactly when their values in $F$ agree.
This gives an injection on all affine tests, natural by precomposition in
a chart. Its image lies in `InReduction` since each chart is reduced.
Conversely, given a factorization $\operatorname{Spec}A\to Z\to X_n$
with $Z$ reduced, `exists_stageInclusion` supplies a transition to a stage
$X_m$ where the image of $X_n$ lies in $U_m$. The composite $Z\to X_m$
therefore lifts to $V_m$, giving the required map to the union. The test
algebra $A$ can have nilpotents throughout this argument.
