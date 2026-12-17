# Pinned action on the characteristic morphism and Kostant section

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11,
uses the action by pinned automorphisms on the split Lie algebra to
descend the Chevalley morphism and the section (1.3.4). For a split
pinning over a field, `pinnedLieAction` takes the differential of each
pinned lift of a based automorphism of the full root datum. The identity
and composition laws follow from those of `Lie.vectorMap`.

`IsCharacteristicMap.invariant_ext` compares two invariant morphisms from
the Lie vector scheme to a toral quotient. The hypothesis that a
characteristic map exists provides the restriction isomorphism on
invariant functions. Pullback of any target function along either
morphism is invariant by evaluation on affine tests. To compare their
restrictions it suffices to evaluate on the universal toral point,
represented by a dual-number tangent by `toralTangent`. Thus agreement
on toral tangents implies equality of the morphisms.

`IsCharacteristicMap.pinned` applies this test to the two paths around
the equivariance square. Compatibility of the differential with
conjugation gives invariance. On toral tangents the pinned square
intertwines the inclusions. Pullback of a character by the lifted torus
automorphism uses the inverse weight transformation, precisely the one
in `toralSpaceTransport_hom`. Equivariance of the toral cover gives
agreement on these tangents.

In good characteristic `InKostantSlice.map` transports the slice along
any isomorphism of split pinnings. The differential commutes with
extension to a test algebra and carries the principal centralizer and
the lowering vector to their counterparts. Mapping the span of the
centralizer therefore gives the required inclusion. For a Kostant
section, `IsKostantSection.pinned` applies the retraction formula at the
transformed section point and uses equivariance of the characteristic
map. Evaluating at the universal point of the quotient yields equality
of the morphisms.
