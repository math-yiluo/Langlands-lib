# The natural Aubert square from proper-rank epimorphisms

For a connected reductive group over a nonarchimedean local field, let $D$ be `rationalAubertFunctor`. Let $j$ include the finite-length representations in the category of smooth complex representations of the rational points. Fix the torus, cocharacter and ordering used to construct $D$, and let $n$ be the number of simple roots. Write $j_t$ for the ambient inclusion of `rationalFiniteRank` at $t$.

`rationalAubertFunctorInvolutivity_iff_properRankEpi` proves the equivalence of the following two assertions, each quantified over all the group data.

* There is a natural isomorphism $D^2\circ j\cong j$.
* For each $t<n$, there is a natural transformation $D^2\circ j_t\to j_t$ with epimorphic components.

The first assertion gives the second by restriction. The construction in the other direction is `rationalAubertSquareIsoOfProperRankEpi`. The existence of the proper-rank maps remains a hypothesis of this construction.

## Proof

1. `SmoothRep.squareIsoOfEpi` applies to an endofunctor preserving finite length and short exact sequences of finite-length objects and carrying irreducibles to irreducibles. Its square and the identity both carry an irreducible to a representation of length one. `isoOfLengthComparison` extends this length equality by exactness and turns each surjective component into an isomorphism. Its forward map is the given component, so naturality is exactly the original naturality equation.
2. For a realized rank $t\le n$, `rationalAubertRankSquareIsoOfProperRankEpi` uses `rationalAubertExact` and the preceding argument when $t<n$. When $t=n$, `rationalCuspidalAubertIso` identifies the restricted Aubert action with the identity. Whiskering by $j_t$ gives $D\circ j_t\cong j_t$. Applying $D$ to this comparison and composing with it handles the square, including when $n=0$.
3. The decomposition `rationalAubertDecomposition` splits each object into support blocks. A block indexed by the association class represented by $I$ has rank $|I|$ by `rationalAubertSupport_rank`. The bound $|I|\le n$ suffices for step 2. `glueFiniteLengthStrata` assembles the resulting comparisons for the additive functors $D^2$ and the identity by means of the block projections and inclusions.

Finally `rationalAubertContragredientNaturalCommutation_of_properRankEpi` applies `rationalAubertFunctorInvolutivity_iff_contragredientCommutation` to the resulting natural square.
