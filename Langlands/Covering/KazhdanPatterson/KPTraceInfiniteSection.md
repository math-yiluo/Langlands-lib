# The infinite lift for the KP trace cover

For rank $r+1$ with $r>0$, `KPTraceCoverData.exists_infiniteSection` constructs
a continuous homomorphism from the infinite general linear group into the
adelic cover. Its projection is the usual inclusion of the infinite part.
The hypotheses are the primitive root in the trace data and
`KPMezoAssumptionOne`.

This is a consequence of the arithmetic hypotheses and local splitting.
For $n>2$, the primitive root excludes real embeddings. At each infinite
place, evaluate the infinite matrix and use the completion isomorphism to
obtain a complex matrix. This continuous homomorphism into the product
of the complex matrix groups is followed by `kpAdelicComplexLift`, with
splittings supplied by `exists_kpComplexPlaceLiftFamily`. The composite
is continuous by `continuous_kpAdelicComplexLift`. Its finite components
project to the identity and at the complex components the completion
isomorphisms cancel. Equality follows by `kpAdelicGL_ext`.

For $n\le 2$, coprimality with $2$ gives $n=1$. The kernel of the adelic
projection is killed by $n$, hence trivial. The projection is open and
surjective, so the inverse is continuous. Compose it with the inclusion
of the infinite part.

`traceInfiniteMap` chooses a single such splitting, independently of the
measure. For a finite right-invariant measure, `continuous_infinite_orbit` gives
continuity of the resulting orbits on automorphic $L^2$ by composition
with `continuous_kpL2RightAction_orbit`. The lift centralizes every element
whose infinite projection is trivial by `kpCommute_archimedean_finite`.
