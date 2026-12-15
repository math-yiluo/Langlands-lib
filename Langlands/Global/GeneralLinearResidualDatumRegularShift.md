# Regular shifts of weighted Gram entries

`IsRegularCoefficientStrip` describes an unweighted coefficient measurable jointly, holomorphic on almost every transverse slice of the closed strip, and of uniform polynomial growth in the full imaginary variable. Evaluating on a wall preserves measurability and the polynomial bound by the inverse line coordinates.

`weightedEntry_regular` assumes a matching rank chart and a smooth compactly supported height test. Multiplication by the two profile transforms converts the polynomial estimate to integrable decay by `laplaceWeight_mul_strip`. Applying `wallEntry_eq_of_regular` and identifying line and plane parameters at both ends proves invariance of the weighted pairing. This implements the regular contour move for a single weighted term, motivated by the change of base in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, III.6, p. 662.

For a strip from zero to a nonnegative coordinate, `weightedEntry_mem_of_regular` deduces membership of the outer entry in the interval Gram span by the zero-wall bound. The extra proposition defining the span must hold if only one interval is present. `weightedEntry_one_mem` also treats one interval directly for an arbitrary coefficient when that proposition holds. Both the real centre space and its Euclidean copy are then subsingletons, so the real part is zero and integrability is automatic.
