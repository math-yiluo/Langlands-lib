# Descent across the surviving twists

`CommonTwists.Covers.Integrals` collects the original orbital data for the comparison in Waldspurger, §5.4, pp. 153–155. The common refinement, integral family of covers, pinned chart, and relative transfer factors are parameters. The character, its restriction, the neutral conjugation property and the exponential inputs are common. Each twist has its own regular images, standard charts, level conditions, arrangement and cells. The evaluation hypothesis represents the original distribution on compactly supported locally constant tests in the orbit pair measures.

`Integrals.presentation` applies `pinnedPresentation` to each twist. The following consequences use this same family.

* `changes` gives the change of variables on each face for every system of measures satisfying the local normalization. It applies `changes_of_normalized` with the integral adjoint model selected for that twist.
* `weighted_groups` uses `TwistPresentation.expansion` to choose the heights and normalized measures for each twist. It keeps the disjoint union of the face sets. `scaled_fibres` incorporates each base scalar and the reciprocal number of twists. `groups_sigma` then gives the regrouping of every group term, and the conclusion retains the row formula for the chosen normalized measures.
* `groups` assumes the absolute comparison data and equality of the two lifts at each twist. Then `AbsoluteData.one_iff` gives scalar one. Given identifications of each normalized family of measured faces with one fixed family of Lie rows, `TwistPresentation.groups` gives a single regrouping of the group terms by those rows. These identifications are an explicit input.

The diagram is unramified. In particular these comparisons do not address the ramified alternative in §5.4(i).
