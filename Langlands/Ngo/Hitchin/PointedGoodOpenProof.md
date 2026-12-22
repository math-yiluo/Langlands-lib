# Constructing the good open

`pointedGoodOpen` proves `PointedGoodOpenStatement`, the application of
Ngô §§5.6.5–6 and Proposition 5.7.2 in §7.8.2.

## Removing the high levels

If the set of deficient indices is nonempty, choose its least element
with `Nat.find`. Take the complement of the closed upper locus at that
index. Minimality shows that a point lies in this open precisely when
its defect is smaller than every deficient index. If the set of indices
is empty, this condition describes the whole base. The condition gives
uniqueness by extensionality.

`IsGoodOpen.at_first` writes the complement as the union of all the
levels from the first deficient one onward, using a point's actual defect
as its index. `IsGoodOpen.contains` uses transitivity of the order to
put the levels up to a bound in the good open whenever all deficient
indices exceed that bound.

## Affine dimensions

`affineDimension_of_ranks` takes the relative identity component of a
smooth commutative group and pulls it back to the geometric point.
`GeometricChevalley.on_component` realizes the ranks on that particular
component. This gives `HasAffineDimensionAt` at the scheme point.

`IsGoodOpen.regular` uses `deltaAtPoint_closedPoint` to evaluate the
defect at the image of that geometric point. Uniqueness of the affine
dimension then identifies the pulled defect levels with the affine
dimension strata. For a deficient index the pullback is empty because
the chart maps into the good open. For every other index the bound
follows by `flatCodimension`. The minimum inequality is
`IsDeltaRegular.minimum_le_codim`.

## Varying the line bundle

`pointedGoodEscape` first applies `pointedEscape` to the deck sections
of the represented torsor. The chosen degree threshold therefore works
uniformly in the line bundle, marked section and pointed open. For the
twisted cover, the good characteristic hypothesis gives the cover
properties and invertibility of the Weyl order. The deck sections give
the free action needed by `cameralDeltaLoci`. Its loci are applied to
the open immersion of \(Q\) followed by `forgetToRegular`, the map
forgetting the marked lift.
`lociGoodOpen` now gives the open, and the escape bound gives the
claimed inclusion by `IsGoodOpen.contains`.
