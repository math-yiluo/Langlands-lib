# A proper semistable curve is a nodal pinching

`Langlands.AbelianScheme.semistableNormalization` proves
`Langlands.AbelianScheme.SemistableNormalizationStatement`. Given a
proper semistable curve `p : X ⟶ Spec k` over an algebraically closed
field, it constructs the components, finite maps, rational branch pairs,
and equalizer on sections required by `NodalNormalization p`.

## Normalization and branches

Let `Y` be the relative normalization in the smooth locus of `X`, with map
`ν : Y ⟶ X`. The module `SmoothLocusNormalization` identifies `ν` over the
smooth locus with an isomorphism by smooth base change of relative
normalization. In the neighbourhood of a node, the completed node model
first supplies the affine chart relations through degree three. The
smooth part of the chart is the basic open of the sum of the two
coordinates. On this chart the normalization ring is the integral
closure in the localization at that sum. The two branch ideals give
exactly two points over the node and their intersection consists of the
images of elements of the node ideal. The same calculation gives
finiteness and discrete valuation stalks at the branches. It follows
that `ν` is finite and surjective and that `Y` is smooth of relative
dimension one over `k`. Composition with `p` makes `Y` proper. The
isomorphism over the dense smooth locus and smoothness of `Y` are the
geometric features of the normalization of a reduced curve.

The connected components of `Y` form a finite clopen cover because `Y`
is Noetherian. Their open inclusions are also closed immersions.
Restricting `ν` to them gives finite maps to `X`, and the components stay
smooth of relative dimension one and proper over `k`. They are
geometrically connected since `k` is algebraically closed. The proof
indexes this cover and the finite set of nodes by finite types `Fin n`.

The two points above a node are closed, since a finite map has discrete
fibres and the node is closed. Each point gives a `k`-rational section
of `Y → Spec k`, which factors through its open component. The two
images in `X` are equal as morphisms because rational sections over `k`
are determined by their closed points. The resulting points in the
components are pairwise distinct by the two-point fibre calculation
and the distinct images of different nodes.

## Sections

Sections on the preimages of an open of `X` in the components glue
uniquely to a section on its preimage in `Y`. Pairwise disjointness makes
the compatibility condition on overlaps automatic. Pullback from `X`
to `Y` is injective because `ν` is surjective and `X` is reduced. This
gives the injectivity field of `NodalNormalization`.

For the lifting field, let `U` be any open of `X` and glue the given
family to a section `g` over `ν⁻¹U`. The assumed equal values at paired
branches remain equal for `g` because evaluation commutes with the
open inclusions. To descend `g`, use the isomorphism on the smooth part
of `U`. At each node in `U`, choose a node chart contained in `U` and
restrict `g` to the preimage of that chart. Subtract the pullback of its
common branch value, regarded as a constant section from `Spec k`.
Both evaluations of the difference are zero. The local branch-ideal
intersection therefore puts the difference in the image of the chart
ring. Adding the constant section back gives a lift of `g` on the chart.
The local lifts agree on overlaps by injectivity of pullback. The sheaf
condition glues them to a section over `U` with the required pullbacks.

This realizes the normalization and the two branches in Bosch,
Lütkebohmert and Raynaud, *Néron Models*, §9.2, proof of Example 8. The
local part of the equalizer corresponds to the difference of the two
branch evaluations in the Stacks Project, *Algebraic Curves*, Example
15.2 (Tag 0C1J) and Lemma 16.3 (Tag 0C1X). The split-node completion and
its two rational branches correspond to Lemma 19.11 (Tag 0CBW).
