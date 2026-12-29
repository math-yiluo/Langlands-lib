# From geometric cap models to the nonstandard local comparison

This module specializes the [chart argument](ChartProduct.md) for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–8.8.7, with the [support inputs on each chart](StableCapChart.md) explicit.

`TracePair.HasCapCharts` requires two complexes on one arithmetic base with stable fibre identifications at the same finite point. They admit a common transverse open and support cover with cap models for each side on each member of the cover. The finite point can lie outside the transverse open. `TracePair.HasCapCharts.charts` applies `HasTransverseCapCharts.charts` without moving this point or changing the fibre identifications.

`LocalPair.HasCapProducts` requires integral models, local Picard data with scheme models and fixed scalar descent, and bounded torus models giving the neutral kernels. For every sufficiently large positive residue degree there must be a trace pair of that degree with the stated cap charts. The local data are fixed before the degree is varied.

`nonstandard_of_cap_products` applies the chart construction to each such trace pair and then uses `nonstandard_of_chart_products`. Its conclusion is `NonstandardStatement`, the integral identity of Theorem 1.12.7. The result is conditional on these geometric realizations for every local pair and on the proper ceiling, splitting, support geometry, strict local cap, cap row, filtration, stalk product action, character averaging, character symmetry and stable support meeting statements.
