# Smooth Gram coefficients and the diagonal Weyl formula

`StandardExpansion.smooth` restricts each analytic scattering coefficient to a real spectral line. The proof extends the line to a complex line, uses complex analyticity there, and restricts scalars to the reals. The finite sum in `weylGram` then gives joint real smoothness by composition, conjugation and multiplication.

`CompactDiagonal` records a uniform, exponentially small error on each bounded interval of nonzero spectral parameters. The main terms are twice the truncation radius times the first diagonal coefficient, the difference of the first partial derivatives divided by $i$, and the paired pole with frequency $R/\pi$ and prefactor $\pi$. The two diagonal coefficients agree everywhere, and the two crossed coefficients agree at the origin. No estimate at the origin is required.

`compactDiagonal_of_weyl` deduces this from the two-variable `WeylEstimate`, joint continuous differentiability of the coefficients and eventual continuity of the pairing on each compact square. Apply `WeylEstimate.origin` along both axes in the unit square. For nonzero parameters enlarge the bound by one so that every diagonal point lies in the interior, and apply `WeylEstimate.diagonal` with the same error for all such parameters. The constants and the threshold for the radius may depend on the interval.
