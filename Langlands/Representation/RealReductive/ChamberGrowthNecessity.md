# Necessity of the leading-exponent bound for chamber growth

`HasClosedChamberGrowthBound` names the polynomial times exponential bound
in `GrowthCriterion`, with one constant and one polynomial degree for the
whole closed chamber and both compact factors.

`leadingExponents_sub_rho_le_of_closedChamber_bound` proves the necessity direction
of the growth criterion in Casselman–Miličić, *Asymptotic behavior of matrix
coefficients of admissible representations*, Theorem 7.1. It applies to a
normalized chamber expansion with finitely many leading exponents.

The trace form formula gives positive homogeneity for Cartan length on the
split part. Dividing `T + t • H` by `1 + t` places it on the compact segment
joining `T` and `H`. Continuity bounds the length of the exponentials on
this segment, so the polynomial factor on the affine ray is controlled by a
constant times `(1 + t)^N`. For a shift `m` strictly above `(η + ρ)(H)`,
multiplying the function by `exp (ρ(T + t • H) - m * t)` gives a factor
that decays exponentially in `t` and dominates the polynomial. The ray
vanishing theorem then gives `Re ν(H) - ρ(H) ≤ η(H)` on the closed chamber.
