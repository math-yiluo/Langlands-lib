# Realizing the auxiliary sequence along an arc

`Langlands.Ngo.Local.auxiliaryGroupSequence` proves the sequence over
the formal disc in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.9, pp. 51–52, for smooth affine realizations of the cameral root functors.

The polynomial formula determines the base morphism uniquely by
extensionality. With this morphism fixed, restriction of scalars along
the arc followed by restriction along the base map evaluates a test
algebra at the composite arc. The two `arcRootIso` isomorphisms thus
identify points of the two pulled-back groups with root points on
compatible tests. Affineness and smoothness used here follow by base
change.

The proof restricts `AuxiliaryRoot.inclusion`, `AuxiliaryRoot.projection`
and `AuxiliaryRoot.sectionMap` to these tests. The first is injective,
its image is the kernel of the second, and the third followed by the
second restricts characters along \(Q\hookrightarrow X\). Transport
through the two point isomorphisms preserves all three facts.
`Langlands.GroupScheme.affineTorusQuotient` then gives the scheme maps,
monicity, smooth surjectivity and kernel equality on arbitrary tests.
A basis of the free finite root lattice identifies \(D(Q)\) as a split
torus.

For the character identities, the proof uses `AuxiliaryRoot.cover` on
the test algebra over the original arc. Its formula on pure tensors
specifies the comparison of the two cover rings. The point identities
of the scheme maps reduce the two claims to `AuxiliaryRoot.inc_spec`
and `AuxiliaryRoot.proj_spec` after taking the underlying elements of
the units.
