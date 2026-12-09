# The compact boundary model for the covering equations

`CoverBoundaryModelConstructionStatement` constructs a compact boundary model near each parameter of an admissible covering system. The inputs are a rational splitting, compatible standard radical lifts, an Iwasawa compact and split Siegel coordinates, rational representatives with polynomial height control, and a compact finite level.

The proof chooses a convolution equation whose eigenvalue is nonzero at the base parameter. On a neighbourhood where that eigenvalue stays nonzero and the residual coefficients are bounded, level averaging gives smoothing kernels that preserve the equation. The weight rates satisfy the chamber and residual estimates and the compact box restriction estimates. The Hilbert space on the lifted rational quotient pulls back isometrically to the weighted frame.

The left boundary family restricts the folded components and residuals. The right family restricts the normalized smoothed vector to the boxes and vanishes on the residual coordinates. The left family embeds at the base point by the residual norm estimate. The right family is compact by the box estimates and vanishes on the kernel of the combined smoothing operator there.

For an actual solution, the scalar box restrictions and the vanishing residuals give weighted square integrability. Its quotient class has a representative whose pullback is the original solution. The level-averaged convolution equation recovers the solution pointwise from this class. The almost-everywhere component and residual formulas then give equality of its boundary images.

This adapts Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, §§7.4 and 7.6, and the linear construction in `AdelicLocalFinitenessBoundaryModelConstruction`.
