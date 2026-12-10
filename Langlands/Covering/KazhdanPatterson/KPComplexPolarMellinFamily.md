# Banach-valued continuation for the complex polar integral

The angular integral of an amplitude on the disk can take values in a
complex Banach space, such as the continuous functions on a compact
parameter space. `kpComplexPolarMellinFamily` assumes a uniform quadratic
remainder after subtracting the constant and real-linear terms. It gives
a Banach-valued holomorphic continuation of the product of the reciprocal
Gamma factor and the polar Mellin integral to \(\operatorname{Re}u>-1\).

Decompose the amplitude into its affine part and its remainder.
`kpBanachComplexPolarNormalization_spec` continues the affine part.
Its angular coefficients are supported in frequencies \(0,\pm1\), where
the reciprocal Gamma factor cancels the corresponding Mellin poles.
The angular mean of the remainder still vanishes quadratically in the
radius because the angular phase has unit norm.
`TruncatedMellin.differentiableOn_mellin_remainder` then continues the
Mellin transform of that mean directly. On the half-plane of absolute
convergence, linearity of the angular and Mellin integrals identifies
the sum of the two continuations with the required integral.
