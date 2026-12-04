# The finite Betti section diagram of the Harris coefficients

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, consider the inverse system of finite coefficient sheaves
with values in the reductions `Λ / ℓ^n Λ` of a stable lattice. The module
`Langlands.Shimura.PEL.HarrisTaylorCMClassicalAssociatedSystem` gives the
complex analytic version on the complex level
`X = (cmHarrisComplexOverTower …).obj U`: the inverse system
`cmHarrisComplexTopologicalCoefficientSystem` of sheaves on the opens of the
complex points `Xcl = ArtinComparison.complexPoints X`, with the natural
isomorphism `cmHarrisComplexTopologicalCoefficientSystemAssociatedIso` to
the classical associated system
`cmHarrisComplexClassicalAssociatedCoefficientSystem`. This module evaluates
this inverse system on an open `O` of `Xcl` and identifies it, with its
transition maps, with a product of the finite Betti section systems
`cmHarrisBettiCoefficientSectionSystem` of
`Langlands.Shimura.PEL.HarrisTaylorCMBettiCoefficientSectionsSystem`. The
coefficients are modules over `R = HarrisCoefficientIntegers K p`; no
extension of scalars occurs.

The notation is that of `Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSections`:
`u` is a complex uniformization, and `cmHarrisCoefficientComponentOpen … O j`
is the open of the Betti level `cmHarrisComplexPoints D C U` induced by `O`
on the copy labelled `j : u.index`.

## The product system

`cmHarrisBettiSectionProductSystem … O : ℕᵒᵖ ⥤ ModuleCat R` sends `i` to the
product over `j : u.index` of the `i`-th term of
`cmHarrisBettiCoefficientSectionSystem` on `cmHarrisCoefficientComponentOpen … O j`,
and an arrow to the product of the transition maps.

## Comparison of inverse systems

`cmHarrisClassicalAssociatedSectionProductIso … O` is a natural isomorphism
from the evaluation at `(opensInclusion Xcl).obj O` of the classical
associated system to `cmHarrisBettiSectionProductSystem … O`. Its components
are `cmHarrisClassicalAssociatedSectionsIso`. For naturality, a section of
the finite Betti system is determined by its values on the fine images of
points of `C.Domain × G(𝔸_f)`, because the fine quotient is surjective
(`isQuotientMap_cmHarrisBettiCoefficientProjection`). At such a point:

- `cmHarrisBettiCoefficientReduce_apply` computes the transition of the
  Betti system as the coefficient reduction of the value at the finer level;
- `ArtinComparison.classicalAssociatedSystem_map_comparison` shows that the
  transition of the associated system followed by the cross-cover map along
  the cover transition equals the map induced by the coefficient reduction;
- `constantAssociatedSectionFunction_crossCover` and
  `constantAssociatedSectionFunction_map` evaluate both;
- `cmHarrisCoefficientOpenProductHomeomorph_map` matches the points at which
  they are evaluated.

`cmHarrisTopologicalCoefficientSectionProductIso … O` is the natural
isomorphism from the evaluation at `O` of
`cmHarrisComplexTopologicalCoefficientSystem` (through `sheafToPresheaf`) to
`cmHarrisBettiSectionProductSystem … O`. It composes the whiskered
`cmHarrisComplexTopologicalCoefficientSystemAssociatedIso` with
`cmHarrisClassicalAssociatedSectionProductIso`.

## Restriction of opens

`cmHarrisTopologicalCoefficientSectionProductIso_restrict`: for `O' ≤ O`, a
stage `i`, a label `j` and a section `s` of the `i`-th sheaf over `O`, the
`j`-th component of the image of the restriction of `s` to `O'` is the
restriction `cmHarrisBettiCoefficientSectionsRestrict` of the `j`-th
component of the image of `s`. The proof uses naturality of the component of
`cmHarrisComplexTopologicalCoefficientSystemAssociatedIso` and
`cmHarrisClassicalAssociatedSectionsIso_hom_restrict`.
