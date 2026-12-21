# The reduction of an ind-scheme

For a sequential presentation $P$ of $F$ with stages $X_n$ over $k$,
`InReduction A x` asks that some representative of $x$ on $\operatorname{Spec}A$
factor through a reduced scheme over $k$ on its way to a stage $X_n$.
Equivalently it factors through $(X_n)_{\mathrm{red}}$ for some $n$, by the
universal property of reduction. The factorization condition is meaningful
also for nonreduced tests. On reduced tests it holds for every element,
since a representative exists by exhaustion and the test itself is reduced.

`P.Reduction` gives a reduced scheme locally of finite type over $k$
with a natural injection on all affine tests into $F$ whose image is
exactly `InReduction`. Thus it represents the union of the reductions
of the stages.

`ReductionStatement` asserts existence over an algebraically closed field
for a presentation by finite type stages with `HasBoundedNeighborhoods`.
The criterion is motivated by the local finiteness in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.2.1. Bounded open neighborhoods
allow one to glue open subschemes of the reduced stages. The statement
is a general representability criterion. Its application to a particular
fibre requires the boundedness hypothesis for that fibre.
