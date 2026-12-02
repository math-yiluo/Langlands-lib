# Nonvanishing of the completed cuspidal pair function on `Re s > 1`

The denominator `omittedPairDenominator` is the product of the entire
denominators of the reciprocal local factors at the finite places in `S`
and at the archimedean places. It is entire and avoids zero in every
punctured germ, since each factor has isolated zeros.

For certified finite pair L-data, the finite factors outside `S` match the
Satake factors of the partial Euler product. In a sufficiently far right
half-plane, decompose the full finite product into the product over `S`
and the partial product. Away from the zeros of the omitted denominator,
multiplying by it cancels the omitted factors, including the archimedean
product. This gives `omittedPairDenominator_mul_meromorphicEq_partial`
by the meromorphic identity principle on the connected complex plane.
The comparison is an equality on punctured germs and allows arbitrary
meromorphic representatives for the two continuations.

If both cusps are trivial on the positive split centre, their central
characters are unitary. `partialPairContinuationReduction` gives a
meromorphic representative of the partial function and identifies its value
on `Re s > 1` with the exponential of its convergent logarithmic Euler
series. The two-point pole profile makes the completed function analytic
on this half-plane. The partial function and the completed function times
the omitted denominator are both continuous there, so the punctured equality
holds at the point. The exponential is nonzero, proving
`completedPair_analyticAt_and_ne_zero_of_one_lt_re`.

This argument gives the open-half-plane part of the denominator nonvanishing
used for the shifted completed pair ratios of Mœglin–Waldspurger. Their
bounded-ordinate strip just to the left of `Re s = 1` also uses the boundary
nonvanishing theorem.

## Sources

- H. Jacquet and J. Shalika, *On Euler products and the classification of
  automorphic representations I*, Amer. J. Math. 103 (1981), Theorem (5.3),
  the absolute convergence of the partial Euler product on `Re s > 1`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*,
  Springer, 2024, Theorem 11.7.1, the completed pole profile.
- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
  École Norm. Sup. 22 (1989), 605–674, §II.1 (1)–(3), pp. 644–645
  (PDF pp. 41–42), and §III.2, pp. 651–653 (PDF pp. 48–50).
