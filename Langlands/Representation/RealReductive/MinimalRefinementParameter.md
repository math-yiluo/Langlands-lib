# The parameter of a minimal refinement

The split part of the minimal refinement \(S\) is the direct sum of the
original split part of \(P\) and the split part of the pair on the Levi.
`refinementSplitProjection` and `refinementLeviProjection` are the two
projections. Given a fixed inducing parameter on the Levi, `refinementParameter`
is the complex affine map from the original parameter space to that of \(S\).
It extends the sum of the original and Levi shifted exponents over the
split direct sum, then subtracts the half-sum of roots of \(S\).

The shifted exponent therefore restricts on each summand to the shifted
exponent in that stage of normalized induction. This is the parameter
matching for the induction in stages used by Bernstein–Krötz, §11.3,
proof of Theorem 11.5.
