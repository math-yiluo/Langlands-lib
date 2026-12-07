# Values of the analytic torsion sections on the Betti copies

This module computes, point by point, the isomorphism
`cmHarrisTopologicalCoefficientSectionProductIso … O` of
`Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSectionSystem`. That
natural isomorphism identifies the sections over an open `O` of the complex
points `Xcl = ArtinComparison.complexPoints X` of the inverse system
`cmHarrisComplexTopologicalCoefficientSystem` (the analytic sheaves with
values in the reductions of the stable lattice, Harris–Taylor §III.2,
pp. 94–95) with the product, over the copies `j : u.index` of the complex
uniformization `u`, of the finite Betti section systems
`cmHarrisBettiCoefficientSectionSystem` on the opens
`cmHarrisCoefficientComponentOpen … O j`.

The notation is that of `Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSections`.

## Statement

`cmHarrisTopologicalCoefficientSectionProductIso_hom_apply O i v j x` takes
an index `i : ℕᵒᵖ`, a section `v` of the `i`-th analytic sheaf over `O`, a
copy `j : u.index` and a point `x` of the Betti level lying over the open
`cmHarrisCoefficientComponentOpen … O j`. It states that the value at `x`
of the `j`-th component of the image of `v` is obtained as follows:

1. map `v` by the inverse image to `Xcl` of the `i`-th component of
   `cmHarrisComplexEtaleCoefficientSystemAssociatedIso`, which identifies
   the étale coefficient sheaf with the étale sheaf associated with the
   finite coefficient module on the étale cover;
2. move the result from sheaves on the opens of `Xcl` to sheaves on the
   classical site of `Xcl` by the unit of `opensSheafEquiv`;
3. apply the classical comparison `ArtinComparison.inverseImageAssociatedIso`
   at the image `(opensInclusion Xcl).obj O` of `O`, giving a section of the
   classical associated sheaf;
4. evaluate the locally constant function `constantAssociatedSectionFunction`
   of this section at the point `(cmHarrisCoefficientOpenProductHomeomorph … O i).symm ⟨j, x⟩`
   of the cover over `O`.

## Proof

The isomorphism is defined as the whiskered
`cmHarrisComplexTopologicalCoefficientSystemAssociatedIso` followed by
`cmHarrisClassicalAssociatedSectionProductIso`, whose components are
`cmHarrisClassicalAssociatedSectionsIso`. Unfolding these definitions by
`change` leaves the image of `v` under the unit of `opensSheafEquiv` at the
analytic sheaf followed by the functor of the equivalence applied to the
inverse-image map. Naturality of the unit of `opensSheafEquiv` with respect to
that inverse-image map turns this into the composite in the statement.
