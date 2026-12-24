# Corresponding pairs on a K-space and the Levi comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, I.1.8, p. 12 and I.1.11, pp. 16–17, use the disjoint union
of the sets of corresponding pairs over the components of a real K-space.
`KSpace.ChartFamily` allows one geometric norm chart per component with
a single endoscopic space. `KSpace.D` applies `LeviNorm.D` at the source
index. `KSpace.Rows` records that index outside the pair, and `KSpace.Pairs`
records it on the source point. `KLeviNormStatement` identifies these types
by an equivalence preserving both points and the index. Nonemptiness is
therefore equivalent to nonemptiness on some component.

For a `KLeviSpace`, only indices admitting the parabolic class are used.
The forward square of I.3.3, p. 60 is formulated for charts satisfying
Weyl compatibility and aligned by the same endoscopic inclusion $R$ on
those indices. Geometric correspondence and membership in the rational
norm fiber pass to the ambient space. For a Levi pair already in $D$, the
image is in the ambient $D$ exactly when the included source is strongly
regular in the ambient group. Here `TwistedTransferFactor.StronglyRegular`
uses the full geometric stabilizer. The block example in `BlockCorrespondence`
explains why checking only in the Levi would be insufficient.

The map on `StrongPairs` is an embedding for injective $R$ on rational
points, a property also asserted for every `LeviSpace.normInclusion`.
The statement does not construct aligned charts from a datum or deduce
ambient relevance from Levi relevance. The nonemptiness criterion is
internal to a single K-space.
