# Continuous tests of smooth induced sections

Let \(A_z\) intertwine the smooth normalized inductions at \(p(z)\) and
\(q(z)\), where the inducing representations are unitary and the exponent
maps are entire. Fix reference exponents \(x,y\). The function
`smoothPictureCoefficient` applies a linear functional \(L\) to
\(A_z F\) in the fixed models at \(x,y\), using flat transport on both sides.

Suppose each \(A_z\) is continuous in the smooth induction topologies for
\(z\in U\). Assume complex differentiability on \(U\) against all continuous
Hilbert tests of the output in the model at \(y\), for every flat input
at every reference exponent. Then `differentiableOn_smoothPictureCoefficient`
gives complex differentiability on \(U\) for every \(L\) continuous in
the smooth topology at \(y\).

The argument derives this implication from the Hilbert realization of smooth
induction and the derivative formulas in `ArchimedeanFlatDerivative`.
By `SmoothInductionHilbertEquiv` and `HilbertSmoothTopology`, all the Hilbert
norms of word derivatives together induce the smooth topology. Continuity
of \(L\) therefore bounds it by a constant times the maximum of finitely
many of these norms. Hahn–Banach on that finite product and decomposition
into coordinate maps give `exists_smoothTest_expansion`.

To differentiate the output at fixed exponent \(y\), multiply it by a
scalar induced section of exponent \(y-q(z)-\rho_Q\). The two covariance
laws then give exponent \(y\). A spherical section equal to one on the
maximal compact subgroup gives exactly flat transport. For the induction
on words, allow both this multiplier and the input to be finite combinations
of flat sections with entire coefficients. At the empty word, multiplication
by a flat scalar section induces a fixed bounded Hilbert operator by
`InductionMultiplication`. Linearity in both sections gives the result for
the combinations. At each further Lie derivative the product rule gives
two terms. One differentiates the multiplier, and the other passes through
the continuous intertwiner to differentiate the input. Both new sections
remain in the allowed class by `FlatCombination.derivative`. Summing over
the finite expansion of \(L\) concludes the argument.
