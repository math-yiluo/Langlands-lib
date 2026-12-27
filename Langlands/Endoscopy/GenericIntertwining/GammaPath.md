# Whittaker specialization from a path of common-Levi gamma products

This conditional calculation for AGIKMS v3 Theorem 1.8.1 uses the
decomposition of §§2.1–2.3. It assembles adjacent comparisons in a single
frame for the original Weyl representative. The normalizer of §1.7 is
recovered using the common-Levi operator and translation of Appendix A.6,
p. 151.

## The two sets of factors

For \(Q,R\) with the same Levi, `scaledGamma` divides the product over
separating **dual weights** by the product of the field constants for a
list of **reduced roots**. The latter uses `RankOneFields.factor`, including
the squared top-field constant divided by the base-field constant in the
unitary case. The two products can have different numbers of factors.

`GammaPath` starts at the inducing parabolic with a prescribed test and
an empty list. Each step is adjacent and increases the distance from the
start by one. Its coefficient relation uses `scaledGamma` and the tests
match at the shared parabolic. Each domain contains a neighborhood of the
chosen complex point \(s\). The flat-section comparisons on that domain
may have different accumulation points. `snoc_tests` also allows the
forward comparison from `GammaTests` at \(s=0\) when the scale is the
inverse field product.

## Proof and hypotheses

`GammaPath.near` assumes signed chambers, additive gallery products and
meromorphic entries in flat pictures. It continues the diagonal and each
additive operator equality to a punctured neighborhood of \(s\). Uniform
continuation of the last test equation allows the image of a varying
section as input. Minimality and `WeightPartition.between` give the
intersection condition of `SignedChamber.product`, so the dual-weight
products multiply exactly. Concatenation keeps the field multiplicities.

At the pullback parabolic, the concatenated fields must be a permutation
of the original frame's inversion fields. `GammaPath.coefficient` then
uses `wallGamma_shahidi` to evaluate the full product. The independent
ground-field grades are calculated from the given pair assembly. There
is no additional comparison of individual grades along the path.

`ReflectedLine.ordinary_of_gammaPath` takes a reflected line, accumulating
additive overlaps, a list enumerating the signed inversions without
repetition, transport of the Euler weights and the specified Jacquet tests.
It continues the unnormalized equation and specializes the normalized
operator at zero. `exceptional_of_gammaPath` first transports the residual
Jacquet tests by `jacquetBack`. The original self-lift retains the
normalized operator and \(L(\varepsilon)\) acts on the source of the
residual functional.

The adjacent coefficient equations, the geometry and the analytic inputs
remain hypotheses. Applying revised §2.6 to establish an adjacent equation
requires matching the pinning, including the simultaneous character
choice in the gamma and field factors of (S1′). The mixed convention of
(S2′) would require its separate correction.
