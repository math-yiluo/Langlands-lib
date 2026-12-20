# Classical specialization on induced sections

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Theorem 1.8.1(1) (p. 27), Proposition 2.1.7
(p. 38) and §§2.2–2.3, 2.5 (pp. 39–42, 44–47), reduce preservation of the
Whittaker functional to the value of a product. `ClassicalTable.whittaker`
implements the ordinary branch of this reduction in the nonarchimedean
induced models. It allows different source and target parabolics. For the
ordinary classical stabilizer equation take them equal.

On a line of direction `d`, `coefficients` lists the maximal coefficients in
the specified order `l` and `normalizer` multiplies the corresponding
normalizers. `coefficient_eq` and `normalizer_eq` expand the two functions
of the combined spectral step. Consequently `limit` applies the signed
cancellation `product_limit` to the ordered products. It needs the symmetries
of the weights at one in `Stable` and a list enumerating exactly the signed
inversions without repetitions.

`comparison` uses a `Lift.HasReduction` around a point of the initial region.
Its leaves identify inner unnormalized integrals and their local coefficients.
Its product nodes track representative corrections and measure transport.
`Lift.LineEvaluations.of_reduction` yields the initial coefficient identity on
every section. Meromorphicity of the product of coefficients follows from the
single combined spectral step. Normalization is required on a punctured
neighborhood of zero. The `LineEvaluations` data supply continuation of the
source Jacquet integral, meromorphicity of target evaluations on the
unnormalized operator and continuity at zero on the normalized operator.
`Lift.Comparison.whittaker` continues the identity along flat sections,
specializes the product and uses lifts of all sections at zero to conclude
an equality of linear forms.

The result is conditional. In particular identifying the signed permutation
and spectral data of a given representation, constructing the reduction with
these coefficients, and obtaining the analytic and normalization hypotheses
are separate requirements. The limit calculation permits the empty list,
whereas `HasReduction` uses a nonempty factorization.
