# Comparison of quasi-split building extensions

`quasiSplitScalarExtensionComparison` proves both clauses of
`QuasiSplitScalarExtensionComparisonStatement`. The comparison uses the
integer-normalized valuations associated to finite separable extensions in
the Library. Kaletha and Prasad use the common prolonged valuation in
§7.9.2, printed p. 275. Their absolute specialness test in Definition
7.11.1(2), printed p. 278, includes the identity extension.
[Statement and source locators](QuasiSplitScalarExtensionComparisonStatement.md)

## Identity extension

The valuation of the identity extension is surjective. A point of value
`exp 1` for that valuation, together with the power formula on the base
field, gives an integer whose product with the positive ramification index
is one. Thus the index is one and the valuation agrees with the original
valuation. The base-changed maximal split torus factors through the split
part in the target data. Over the identity field extension this factor is
an isomorphism by maximality.

The affine formula of `quasiSplitFiniteSeparableExtension_apartmentMap_vadd`
then gives the same linear part as `apartmentComparison` along the
self-pullback isomorphism. The two apartment maps differ by a constant
translation. Equivariance forces that translation to be fixed by all
normalizer points. Each relative root reflection negates its root, so a
fixed translation is zero in the reduced translation space. Every reduced
building point belongs to a rational translate of the apartment. The
building maps therefore agree, and `isSpecialPoint_buildingComparison_iff`
gives preservation and reflection of specialness.

## Split finite Galois extensions

A maximal torus containing the maximal split torus represents its
centralizer. The supplied torus and the centralizer torus used by the
family are therefore identified over the base field. Over the extension,
the supplied square identifies the split part of this centralizer with
the torus of the target chart.

The chosen splitting tower carries the normalized Chevalley origin of the
original pinning to the normalized origin of the restricted pinning. For
an isomorphism of split tori, the torus restriction of a root family is
ordinary transport of that family. The split root datum is reduced, so
in the formula for a restricted root filtration the only positive
multiple of a root that contributes is the root itself. This identifies
the Chevalley origin over the intermediate field with the literal field
restriction of the origin at the common valuation upstairs. The positive
ramification factor relates that family to the integer-normalized one.

Each automorphism of the intermediate field lifts to the chosen finite
Galois splitting field. Extension of characters and rational points
commutes with coefficient conjugation along the lift. The normalized
upstairs origin is fixed, so its restricted family is fixed as well.
Positive rescaling reflects this equality. The origin remains fixed after
transport to the supplied torus by naturality of the character action.

The transported apartment map has this origin and the linear part
specified by `scalarExtensionDirection` multiplied by the ramification
index. The fixed-origin property of `splitApartmentExtension` gives
Galois fixedness of every chart value. Equivariance of the family member
and of `buildingComparison` gives equivariance on the reduced buildings.
These are the conditions of `IsGaloisScalarExtension`. The general
characterization in `Admissible.ScalarExtensionProof`, applied with the
normalized prolonged valuation and its ramification index, then gives the
required uniqueness.
