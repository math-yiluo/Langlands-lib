# Central averages of regular elliptic terms

`kpTraceRepresentsTerms` relates a function on rational conjugacy classes to a compact test on an ambient group. For every regular elliptic representative the function must give the corresponding weighted geometric term for some compatible measures. No condition is imposed at other classes.

`kpTraceRepresentsTerms.scalar_sum` applies `kpTrace_rational_term_sum` to such a function for the cutoff average. Regular ellipticity persists under scalar translation, so the representation hypothesis supplies measures for each translated term. The result is a single weighted term of `centerAverage` at the original representative.

* `kpTrace_linear_averaged_term` uses the determinant on the norm-one group, compactness of the regular elliptic centralizer quotient and closedness of the orbit. All rational scalars occur, and the equivalence of the top subgroup with the full unit group gives `kpTraceLinearScalarSum`.
* `kpTrace_cover_averaged_term` applies the same argument to the split quotient at a regular elliptic power. The determinant factors through the quotient projection. `kpTraceSplit_center_iff` identifies centrality before and after the quotient, so the assumed description of rational central scalars gives exactly `kpTraceCoverScalarSum`.

These are consequences of central periodization and the rational orbit geometry. They require a continuous central character trivial on the rational center and do not assume equality of the two resulting orbital integrals.
