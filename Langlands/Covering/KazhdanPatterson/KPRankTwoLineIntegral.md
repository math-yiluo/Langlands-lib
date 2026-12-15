# Real coordinates on the rank-one spectral line

`LineIntegral μ p g c` records that the value of `g j` at `t` is `c` times the
integral of `p j` over the quotient variable at the constant coordinate `t`.
The scalar allows the quotient integrals in the two descriptions to use
different Haar normalizations.

`LineIntegral.series` expresses the sum of the real integrals as
\(c\,4\pi\) times `cutoffSeries` with the Weyl-weighted spectral measure.
This factor follows from the definition of `spectralMeasure 1`, which divides
volume by \(2\pi\), and the weight \(1/|\mathrm{Bool}|=1/2\).
The equivalence between `Fin 1 → ℝ` and `ℝ` preserves volume.

`LineIntegral.integrable` transfers `SeriesIntegrable` from the product
measure to the real line. For each index, Fubini gives integrability of the
quotient integral. The integral of its norm is bounded by the integral of
the norm on the product. Summing the bounds, removing the positive finite
spectral weight and scaling by the norm of `c` gives the result.
