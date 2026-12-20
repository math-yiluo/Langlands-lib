# The twisted cameral comparison

`Langlands.Ngo.cameralTwistedComparison` proves
`CameralTwistedComparisonStatement`. This is the comparison on a pinned
outer form in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), pp. 33–37. The split comparison and
its normalization correspond to Proposition 2.4.2 and Lemma 2.4.4.
Definition 2.4.5 gives the root condition used in Proposition 2.4.7.

`cameralTwistedComparison_of_split` reduces the result to
`CameralComparisonStatement` and `CameralFactorizationStatement`. The
proof applies these to the adjoint action using `vectorActions` and the
characteristic map and Kostant section of the given pair. It fixes a
single normalized split comparison `j` and uses its factorization for
all frames.

On an affine test with a section of the torsor, `stabilizerEquiv`
identifies points of the descended stabilizer with split centralizer
points. Apply `j` and transport along the root datum equivalence. The
result embeds the point group into the fixed points with image exactly
the root points. The evaluation of the given root subgroup, obtained by
precomposing the fixed model's evaluation with the inclusion, has an
injective chart with that same image. Hence `exists_local_comparison`
identifies the two point groups. Its evaluation formula holds after
further restriction to any compatible affine toral lift, by naturality
of `j` and the chart formulas for group elements and characters.

The normalization determines each local image point. This gives
naturality, and uniqueness of the normalized split comparison makes `j`
equivariant under pinned automorphisms. Compatibility of the two actions
on characters then gives independence under constant changes of frame.
`comparison_of_local` uses étale descent to glue the point equivalences
and identifies their normalization with `IsCameralEvaluation`. Any
other isomorphism with this property uses the same `j` by split
uniqueness, so it agrees on all framed affine tests and hence globally.

Finally `cameralComparison` and `cameralFactorization` supply the two
split results.
