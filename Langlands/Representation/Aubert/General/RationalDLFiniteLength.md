# Each Deligne–Lusztig cohomology group is a retract of the Aubert image

For every smooth complex representation $X$ of the rational points of a
connected reductive group over a nonarchimedean local field and every
$q\ge0$, `rationalDLCohomologyRetract` gives maps

$$
 H^q(DL(X)) \longrightarrow A(X) \longrightarrow H^q(DL(X))
$$

whose composite is the identity. This is an objectwise assertion, with no
finite-length hypothesis. `rationalDLCohomology_finiteLength` concludes that
every cohomology functor preserves finite length by applying stability
under retracts to `rationalAubertFunctor_preservesFiniteLength`.

The proof is a consequence of the [support calculation](RationalDeligneLusztig.md)
for the signed complex. For a component with support $I$ and $q=|S|-|I|$,
take the comparison isomorphism and its inverse. In every other degree take
the two zero maps, since the cohomology object vanishes there. This treats
even those degrees beyond the length of the complex.

`SmoothRep.fromBlockRetracts` is the one-sided version of the
[gluing construction for isomorphisms](BlockComparison.md). Sum the
component maps in each direction via the projections and inclusions of the
finite decomposition. By additivity, the images of the inclusions under
the first functor are jointly epimorphic. Composing with any such inclusion
reduces the retract identity to the one on that component. Here the first
functor is [additive cohomology](RationalDLTotal.md) and the second is the
[Aubert functor](RationalAubertFunctor.md).
