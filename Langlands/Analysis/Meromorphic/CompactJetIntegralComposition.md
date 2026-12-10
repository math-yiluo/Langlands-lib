# Finite products of weighted integrals on compact test jets

`HasCompactJetIntegralContinuation` describes a weighted integral of point
evaluations on a compactly supported finite jet space with Banach coefficients
and compatible complex and real scalar actions. It asks for a family of bounded
complex-linear maps that is complex Fréchet differentiable within a parameter
set \(U\) in operator norm. On a specified convergence set \(C\), the integrand
is Bochner integrable for every jet, and applying the map gives the integral
times the specified scalar denominator.

`exists_differentiableOn_cleared_integral_pi` combines such continuations over
a finite product of measure spaces. The amplitude is jointly smooth in the
chart variables and vanishes when any coordinate leaves its fixed compact.
Each coordinate continuation is available with arbitrary Banach coefficients
in the coefficient universe. The full continued integral uses the product of
the denominators.

The proof takes a jet in the first variable using
`contDiffOn_compactTestJetSlice`. The resulting family is smooth in the
remaining variables and retains their support conditions by point evaluation.
Induction continues the remaining integral in the first jet space.
`DifferentiableOn.clm_apply` gives complex Fréchet differentiability within
\(U\) after applying the first operator. When \(U\) is open, this gives
holomorphy on \(U\). On \(C\), continuous linear evaluation commutes with the inner
integral and Fubini gives the product integral. Integrability follows from
the product of the integrable scalar weights and boundedness of the
compactly supported amplitude.
