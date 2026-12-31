# Paired trace fibres over sections with simple discriminant zeros

The geometric step of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.6.6 and 8.8.7, motivates this sufficient condition for the nonstandard local comparison. The argument uses the full cameral discriminant of the first family, with a separate realization of paired trace fibres on the resulting open.

## Membership in the open

`CameralChartData.ContainsSimple` fixes a representing isomorphism and a subset of the ambient scheme. For each geometric vector satisfying the prescription outside this subset, supply distinct marks with rational jets in charts of the correct rank. Require membership of the vector in the open whenever the represented section passes `SimpleAt` at every point away from these marks. This is a sufficient condition for membership. No assertion that all points of the open satisfy the arc test is needed.

`AllowsSimple` requires such data with an exceptional subset covered pointwise by affine parametrizations whose dimension falls short by at least the degree of the twist. In a split presentation `ContainsSimple.split` verifies the parametrization condition using the description by smaller section spaces and the dimension estimate for proper equal-rank subsystems.

`simpleOpenThreshold` uses `simpleThreshold` and a geometric vector representing the generic point of the prescribed fibre. The point avoids the exceptional subset by the dimension estimate. The simple zero test applies to the marks supplied for that vector. Hence the generic point belongs to the open, and `hasSection_of_generic` produces a geometric section over the algebraic closure with the prescribed jet tuple.

## Paired realizations

`HasSimpleModels` fixes the curve, cameral data on both sides, defect bounds, number of marks and jet length at least two. For arbitrarily positive twists with a square root it requires an open as above and `HasJetFibers` for the comparison map on that open. `HasSimpleModels.jetModels` raises the degree cutoff before choosing the twist. This gives the surjectivity needed to obtain the open and a section in it. `LocalPair.HasSimpleProducts.jetProducts` retains the integral models, Picard data, descent and neutral kernels.

`nonstandard_of_simple_products` applies `nonstandard_of_jet_products`. It assumes `LocalPair.HasSimpleProducts` for every pair and the ten specified support and cap statements. The construction of the prescribed coordinates, identification of the rational marks, membership and exceptional locus conditions, and realization of the paired fibres remain geometric inputs.
