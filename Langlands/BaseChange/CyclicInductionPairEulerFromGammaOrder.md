# Recovering the pair Euler polynomial from gamma orders

`CyclicInductionPairEulerFromGammaOrderStatement` compares one rational Rankin–Selberg
gamma expression at residue cardinality `qF` with a finite family at
cardinality `qE = qF ^ f`. The forward polynomials have constant coefficient
one, and every forward and dual polynomial is nonvanishing in the open unit
disk. If the order of the first gamma at each complex spectral parameter is
the sum of the orders of the family there, its forward polynomial is the
product of the upper forward polynomials with `X ^ f` substituted for `X`.
The epsilon monomials can have different coefficients and exponents.

In `cyclicInductionPairEulerFromGammaOrder`, when `‖x‖ ≥ 1`, the complex
logarithm gives a parameter `s` with `qF^(-s) = x`.
The reflected point is `qF⁻¹ / x`, of norm less than one, and its `f`-th power
is the upper reflected point. The order formula
`meromorphicOrderAt_rationalGammaExpression` then gives only the forward root
multiplicities. At the spectral parameter `s`, the functions obtained by
evaluating `Q` at `qE^(-s)` and `Q.comp (X ^ f)` at `qF^(-s)` agree.
`meromorphicOrderAt_eval_spectralPoint` transfers their common order to
polynomial root multiplicities. The finite product rule sums those
multiplicities. Inside the open disk both sides have multiplicity zero
because `f` is positive. Equality of roots with multiplicities and
normalization at zero give equality of the polynomials.

This is the polynomial comparison used at the end of Henniart–Herb,
*Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)* (1995),
§8.16, in the proof of §8.1(B). The order comparison and root bounds are the
inputs to this formulation. Retained source ID `henniart-herb-1995-induction`,
SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
