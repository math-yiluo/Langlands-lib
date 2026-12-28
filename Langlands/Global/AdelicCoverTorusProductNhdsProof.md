# An adelic neighborhood from the derived cover and a maximal torus

`Langlands.Global.adelicCoverTorusProductNhds` proves
`AdelicCoverTorusProductNhdsStatement`. Write \(j:C\to G\) for the composite
of the simply connected cover of the derived group with its inclusion, and
\(t:T\to G\) for the maximal torus. The proof applies adelic openness to the
scheme morphism
\[
   f:C\times_F T\longrightarrow G,\qquad (x,s)\longmapsto j(x)t(s).
\]
The two factors need not commute.

## Geometric fibers

The lemma `GroupScheme.geometricallyConnected_subgroupProductMap` derives
geometric connectedness for a surjective product map from geometric
connectedness of \(E=C\times_G T\). Here the second group maps by a closed
immersion and is separated over the base. Inverting the second coordinate
turns the orbit map \(q(x,s)=j(x)t(s)^{-1}\) into \(f\), so \(q\) is also
surjective. The diagonal map from \(E\) gives the stabilizer of the identity.
By `SubgroupProductOrbit.orbit_fibers` and
`QuotientCell.multiplication_isPullback`, the pullback of \(q\) along itself
identifies with the projection
\[
   (C\times T)\times E\longrightarrow C\times T.
\]
Indeed, the two maps to \(C\times T\) send \((b,e)\) to \(b\) and to
\(b e\), using the diagonal inclusion. This projection has geometrically
connected fibers by base change. Geometric connectedness descends along the
surjective \(q\), then transports along the inversion isomorphism.

For the given cover, `derivedCoverMaximalTorusPreimage` makes \(E\) a
torus. Surjectivity follows from surjectivity of the central isogeny and
`derivedMaximalTorusProductSurjectivity`. Smoothness is
`derivedCoverTorusProductSmooth`.

## Passage to adelic points

Both schemes are affine of finite type. The lemma
`isOpenMap_adelic_postcomp` chooses spreads of the source and target by
`numberFieldSpreadExistence` and applies the openness part of
`adelicSpreadSmoothOpen` to the smooth surjection with geometrically
connected fibers. `numberFieldSpreadAffineTopology` identifies the
topologies on the ring points. The homeomorphisms
`affinePointsRingPointHomeomorph` commute with postcomposition, giving
openness on `AdelicGroupPoints`.

The image of the full source is therefore open and contains \(1\), the
image of the identity. Projecting any source point onto its two factors
writes its image as the required product. The set in the statement thus
contains an open neighborhood of \(1\).
