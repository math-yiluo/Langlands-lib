# The integrated Maass–Selberg diagonal

`DiagonalExpansion` records equality of the two cross coefficients at zero,
absolute integrability of the truncated family at all sufficiently large
radii, and its exact diagonal formula away from the zero parameter.
`DiagonalExpansion.of_exact` constructs this from uniform `ExactDiagonal`
identities and the integrability and point hypotheses.

Under `IsPoleNumerator` for both cross coefficients, the paired pole is
absolutely integrable for each nonnegative radius. Subtracting it leaves
$2R a+b$ almost everywhere. `DiagonalExpansion.integrable` takes the
difference at $R+1$ and $R$ to prove absolute integrability of $a$, then
subtracts $2R a$ to obtain the same conclusion for $b$. In the application
to `ExactDiagonal`, $b$ is the difference of the two derivative terms
divided by $i$.

`DiagonalExpansion.tendsto` subtracts the integrated linear term. The limit
is `lineSum b` plus $\pi$ times the sum of the common numerator values at
zero, since $R/\pi$ tends to infinity. `DiagonalExpansion.cutoff` transfers
this asymptotic to a function differing by a vanishing error from the
normalized integral. These deductions use the exact formula and the
numerator bounds without any separate estimate on the derivative density.
