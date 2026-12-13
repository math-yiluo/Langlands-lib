# Normalization on a fixed level

Continuity and the radial limit for polynomial families.

Given `IsPolynomialIntertwiningFamily`, divide its operator by the spherical numerator. The resulting map sends standard spherical vectors to standard spherical vectors whenever that numerator is nonzero. Any intertwiner preserves invariance under the same open subgroup by equivariance.

For a family of sections fixed by one open subgroup, suppose that the restrictions converge pointwise on the level, the characters converge pointwise, and the limiting character is unitary. Each output value of the polynomial operator then converges by its finite sum formula. The nonvanishing and continuity in `UnramifiedRadialFactors` give convergence after normalization too.

Apply this to a radial deformation with constant restriction, using `CompactSections.commonLevel`. The polynomial integral formula in the cone gives absolute convergence for positive times. `RootData.c_inv` identifies the normalized value with the integral divided by the spherical factor, so the resulting limit is `HasUniformIntertwiningLimit` for every choice of representative, direction and section. This is the continuation step of the argument for Keys, *Reducibility of unramified unitary principal series and class-1 representations*, §2, printed p. 398, conditional on the polynomial family and Iwasawa decomposition.
