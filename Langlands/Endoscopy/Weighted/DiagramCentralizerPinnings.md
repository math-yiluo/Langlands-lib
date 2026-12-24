# Pinnings on the two centralizer tori of a diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.2, pp. 147–148, fixes a diagram, uses the neutral fixed torus
in the barred group and compares the ambient connected centralizer
with the barred group by a geometric isomorphism. On the other side,
the diagram identifies the torus of the endoscopic centralizer with
the reference endoscopic torus. The construction here gives the two
comparisons needed for `DiagramAmbientRestriction` from root data on
these particular tori.

Let `V` be a `DiagramOriginalDirection` for an unramified diagram `Q`.
The inclusion `Q.torus.a` makes the neutral fixed torus maximal in
the connected Levi centralizer. The latter represents the centralizer
of `V.x` in the ambient connected centralizer. `maximal` identifies
this dynamic centralizer with the torus centralizer of the map from
\(\mathbb G_m\), uses closedness of the representative and applies
`IsMaximalTorus.comp_torusCentralizer`. Thus `Q.torus.a ≫ V.i` is
maximal in the ambient connected centralizer.

`firstPin` and `secondPin` apply `GaloisPinningData.ofSplittingField`
over the separable closure to `Q.pair.b` and `Q.torus.a ≫ V.i`.
For the second group, connected reductivity follows from the reductive
integral model by taking its generic fibre. The maximal tori split
over the separable closure.

`CentralizerData` takes root datum equivalences from `m` to the first
centralizer and from the ambient connected centralizer to `g`. It
requires the prescribed identifications on cocharacters and the two
star compatibilities. To formulate these compatibilities `leftPin`
transports the base of `m` forward and `rightPin` transports the
base of `g` back. `rebase` chooses root vectors for each transported
base while preserving the torus and its inclusion. This leaves the
initial choices of simple roots unconstrained.

`source` and `target` verify preservation of simple roots using
membership in the images of the bases. In `charts` the first torus
map comes from the source pinned isomorphism. The second is the
inverse of the target torus map. Evaluating
`DiagramStarComparison.cocharacter` and cancelling the target
torus isomorphism gives the two coordinate identities, including
the action by `right.coweightEquiv` in the second chart.

`CentralizerData.restriction` uses the two pinned isomorphisms,
their inner discrepancies and their commuting squares with the
torus inclusions. For the target square it expands the base change
of the composite inclusion and cancels the inverse torus map.
`DiagramOriginalDirection.restriction` then supplies the ambient
restriction for the specified original Borel. Existence of the
root datum equivalences with the stated compatibilities remains
a separate input.
