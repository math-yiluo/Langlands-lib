# Incidence from multiple contact away from prescribed jets

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6 applies the transversality argument of Proposition 4.7.1 away from the points with prescribed jets. This module gives a criterion for the incidence hypothesis of `JetIncidence` using the order of a single polynomial on a moving disc.

## The local condition

`MovingJet.HasContact` concerns a field-valued point of a scheme representing sections. There must be a point of the curve over the same field such that for every descent of this point to an algebraically closed subfield `K` over the base one has the following data.

* In a trivialization at the descended point, a squarefree polynomial over `K` in the fibre coordinates has order at least two on the local arc of the section.
* There are `n` further discs with pairwise distinct centres away from that point and trivializations in which the truncated jets are defined over `K`.

Only rationality of those jets is needed. Their values and the charts may depend on the descent. The polynomial has constant coefficients along the formal disc.

For finite ground field, finite coordinate set and jet length at least two, `HasContact.failure` prepends the contact disc to the other discs. The centre conditions give injectivity of the resulting tuple. The field map from the ground field gives prime characteristic for `K`, which is perfect by algebraic closedness. Thus `coheight_of_contact` supplies the required bound on the first block. The rational jets give the remaining blocks of `MovingJet.Obstruction`.

## Application to the open locus

`CameralJetCoordinates.HasContactCharts` assumes a representative of the section space in the ambient coordinates and an exceptional set of codimension greater than the number of prescribed coefficients. It asks for `HasContact` on all geometric vectors satisfying the prescription and outside both the open and the exceptional set. `HasContactCharts.incidence` splits according to membership of the exceptional set and applies the local argument in the other case. Constructing the discriminant charts and bounding the exceptional locus are separate geometric inputs.
