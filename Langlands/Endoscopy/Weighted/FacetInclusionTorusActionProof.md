# A torus representative for the enclosing action

`inclusionTorusAction` proves `InclusionTorusActionStatement`. The
enclosing chart has a normalized split model by `splitModelGood_of_pieces`
and an integral model at the origin by `originModelExistence`. A torus
point with the required root valuations carries the full fixer into the
integral points by `Chart.ValuationShift.fixer_le_integral`. These
valuation conditions are available for every rational position.

The pointwise fixation hypothesis on the embedded grades implies fixation
of the purely toral vectors in the enclosing grades by `fixes_toralGrade`.
At every depth with denominator prime to the residue characteristic,
`fixerReduction_fixes_toral` transfers this to the adjoint action of the
shifted reduction on split coordinates. The split centralizer result
`exists_point_of_fixes_toral_grades` then places the reduction in the
split torus.

`exists_onTorus_of_fixerReduction` gives a rational torus element in the
full fixer with this reduction. The full fixer condition puts it in the
specified compact. Equality of shifted reductions gives equality of
permutations at **every** depth by `gradePerm_eq_of_fixerReduction`.
