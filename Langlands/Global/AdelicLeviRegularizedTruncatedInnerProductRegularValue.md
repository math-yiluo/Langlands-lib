# Regularized Levi pairing at prescribed twists

Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), §5.2, pp. 320–321, defines the twisted
integral \(I_Q\) and its regularization, and §7, p. 324, displays the
factorization of its terms through the Levi integral. The module derives
the continuation of the weighted Levi integral from a continuation of
\(I_Q\), with a prescribed value of the twist and with the Haar measure
and weight that occur in the Levi pairing.

`exists_negativeCorootParameters_leviConvergence` applies
`exists_integrable_leviPairing_of_eq` to the product of the two relative
truncations for each \(R\subseteq Q\). It absorbs the split-centre
character factors into the exponent. The sum of the finitely many
nonnegative bounds on the coroot evaluations gives a common open cone
of absolute convergence for the terms of the Levi integral.

`exists_hasRegularizedLeviTruncatedInnerProduct_of_regularValue` uses the
rapid-decay threshold for these relative truncations. It chooses an
Iwasawa-compatible Haar measure \(\mu'_M\) and writes the supplied Haar
measure as \(r\mu'_M\). For the given weight \(\beta\), take a compactly
supported bump \(\beta_0\) of integral one and set
\(a=\int\beta-1\) and \(\beta_1=\beta-a\beta_0\). The normalized weights
\(\beta_1\) and \(\beta_0\) both have integral one. For each of them,
`hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct`
supplies a Levi continuation value at the prescribed twist by the
reciprocal cone factor. On one negative coroot cone, the Levi integral
with \(r\mu'_M\) and \(\beta\) agrees with the combination of the two
normalized integrals with coefficients \(r\) and \(ra\).
`hasContinuationValue_sum` extends this combination to the prescribed
twist.

`hasRegularizedLeviTruncatedInnerProduct_zero_of_centralTwist` is a
translation lemma. The vanishing proof uses it to translate a value at a
central twist to a value at zero. This step is derived: Lapid's proof of
Proposition 5 (§6, p. 323) checks nondegeneracy directly at zero through
the affine exponent and Lemma 6 (p. 322).

Each term of the Levi integral depends on the twist through its
evaluation on \(H_R-H_Q\). If \(\xi\) factors through the projection to
\(\mathfrak a_Q\), absolute convergence and the integral are invariant
under addition of \(\xi\). Given a continuation \(I\) that is
holomorphic at \(\xi\), the proof translates its domain of holomorphy
and its open agreement set by \(-\xi\). The continuation
\(\omega\mapsto I(\omega+\xi)\) gives the same value at zero.
