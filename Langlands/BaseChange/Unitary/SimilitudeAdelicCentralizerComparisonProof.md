# Topological and rational compatibility of the centralizer comparison

`similitudeAdelicCentralizerComparison` proves `SimilitudeAdelicCentralizerComparison`.
The starting maps are the abstract group isomorphisms from
`similitudeFibreCentralizerComparison`. They are characterized by conjugation
whenever a coefficient extension carries the diagonal image of the base
point to a conjugate of the ordered norm.

The proof uses continuous maps from the adeles to Hausdorff topological
algebras where such conjugators exist. They separate points on every affine
group. Indeed, the projection to the infinite adeles works by
`similitudeInfiniteConjugacy`. Each finite projection followed by inclusion
into the algebraic closure of the completion works by local stable conjugacy.
The latter inclusion is continuous for the spectral norm, and injectivity on
regular function values suffices to recover the finite component.

Consequently the graph of the comparison is cut out by the conjugation
equations over these algebras. This makes it closed, hence σ-compact. The
first projection is a continuous bijection onto the locally compact source
centralizer. The open mapping theorem gives a continuous inverse, so the
comparison is continuous. A second application gives continuity of the
inverse comparison.

For principal targets the rational comparison satisfies the same equations
by composition of coefficient maps. Separation identifies its extension on
principal points with the adelic comparison. Injectivity of the principal
maps and surjectivity of the rational comparison give the reverse inclusion
of rational subgroups.

Every character is invariant under the conjugations. Separation on the
multiplicative group therefore identifies the character norms on the target
with those on the image under the diagonal map. For the Weil unit this map
reflects and preserves norm one by `similitudePositiveCentreNorm`, applied
to the $l$-th power of a point and the diagonal image of that point. The
image is fixed by the generator and positive real numbers have no nontrivial
$l$-torsion.
