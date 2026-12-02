# Base change and fixed loci for unramified building descent

The local-field case of Prasad–Yu, *On finite group actions on reductive
groups and buildings*, Theorem 1.9 and §1.9.3, uses unramified
extension of the fixed-point group and descent on the buildings.

`IsFixedPointRepresentation.baseChange` compares points on a test
scheme after pullback with points on the same test scheme viewed over
the original base. The point equivalence commutes with the maps
defining both factorization and fixedness. Pullback also preserves the
monomorphism in the fixed-point representation.

`UnramifiedBuildingDescent.isChartIso_semilinearData` applies the
coefficient action of Kaletha–Prasad §9.2.1 to a chart defined by a
torus over the local field. The action on a translated apartment
conjugates the translating point semilinearly and acts inside the
apartment by `KPApartmentData.galoisAffineAction`. The latter preserves
the affine roots by `KPApartmentData.transportedRoots_galoisAffineAction`.

`exists_fixedLocusLift` gives the set-level descent step. An injective
equivariant map with image the second fixed locus maps points fixed
under the first action into the first fixed locus of its target.
Injectivity ensures that a preimage of a point in both fixed loci was
already fixed under the first action.
