# Definedness of the regularized Eisenstein pairing

`Langlands.Global.eisensteinRegularizedPairingDefined_of_exponentGeneralPosition`
derives `EisensteinRegularizedPairingDefinedStatement` from
`RelativeTruncatedInnerProductPolyExpStatement`, which is the relative form of
formula (11), and `RelativeEisensteinExponentGeneralPositionStatement`. The
second premise gives polynomial-orbit decompositions of the constant terms
with nonvanishing paired exponents on the fundamental coweights of the relative
chambers, outside a relatively closed exceptional set.

`Langlands.Global.exists_centralTwist_mem_qRegularSet` chooses a twist for the
ambient integral \(I_Q\). For each standard \(R\subseteq Q\), the regular
set is the complement of the finitely many `qHyperplanes` from the paired
exponents on cone edges. Choose a real-linear functional \(\omega\) with complex
values outside the union of those hyperplanes, and let
\(\xi=\omega\circ\operatorname{pr}_Q\). Idempotence of \(\operatorname{pr}_Q\)
makes \(\xi\) factor through \(\mathfrak a_Q\). On edges indexed by
\(\Delta_0^Q\setminus\Delta_0^R\), the split-coordinate vector has zero
projection and its negative is the corresponding fundamental coweight. The
paired exponent identity and the nonvanishing premise therefore keep \(\xi\)
off those hyperplanes. On the other edges the vector lies in \(\mathfrak a_Q\),
so \(\xi\) agrees with \(\omega\) there.

Adjoining the complement of the equal-central-component parameter set \(Y\)
restricts the definedness claim to the nonresonant points of \(Y\), with a
closed exceptional trace and dense relative complement. At each parameter pair outside the enlarged
set, `exists_regularizedTruncatedInnerProduct_of_qRegularSet` uses formula (11)
and relative truncation rapid decay to give \(I_Q\) a value at \(\xi\).
`exists_hasRegularizedLeviTruncatedInnerProduct_of_regularValue` transfers that
regularity at \(\xi\) to the weighted Levi pairing for the supplied Haar
measure. The Levi integral depends on the twist through \(H_R-H_Q\).
`hasRegularizedLeviTruncatedInnerProduct_zero_of_centralTwist` therefore shifts
the continuation by \(\xi\) to obtain the value at zero. The maximum of the
ambient and Levi thresholds works for the truncation parameter throughout.

This reduction formalizes the definedness step in E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
Proc. 13 (2011), pp. 309–331, `lapid-2011-asymptotic-inner-product-truncated-eisenstein`.
The proof of Proposition 5, p. 323, uses Proposition 4 and Lemma 6, pp. 321–322,
for the nonvanishing premise. Provenance: derived. Lapid evaluates the
continuation of the Levi integral at \(\omega=0\) directly. The Lean proof instead uses
the hyperplanes of the ambient integral from §5.2 (formula (11) in its relative form)
at a central twist \(\xi\), and then the weighted Levi comparison and a central
shift to obtain the continuation at zero on \(M_Q\).
