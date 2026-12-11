# Product integration of a selected finite grid

`kpSelectedFiniteGridReindex` converts interpolation indexed by the image of
the finite places in the set of all selected places to interpolation indexed
by the finite places themselves. It uses the equivalence induced by the
finite-place injection, maps the grid along the resulting embedding of tuples,
and reindexes the product of interpolation functions. The slice-span
membership is preserved.

`KPSelectedGridIntegralStatement` assumes a pointwise finite-grid expansion,
sigma-finite measures at the finite places, and integrability of each
archimedean and finite kernel for the corresponding measures. It expresses
the selected integral as a sum of products of the joint archimedean integral
and the local finite integrals. `kpSelectedArchimedeanGridMeasure` uses
Lebesgue measure on the real coordinates and the standard complex measure
on the complex coordinates. `kpSelectedFiniteLocalMeasure` transports each
finite measure to the completion used by the local cover and preserves the
additive Haar property.

`kpSelectedGridIntegral` uses the coordinatewise measurable equivalence to
transfer integrability and the values of the finite integrals. The product
of the kernels in each summand is integrable by the finite-product and
two-factor integrability lemmas. The result then follows from
`integral_finsetSum`, `integral_prod_mul`, and
`integral_fintype_prod_eq_prod`.
