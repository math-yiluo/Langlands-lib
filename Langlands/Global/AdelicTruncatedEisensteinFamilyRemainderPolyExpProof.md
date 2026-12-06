# Polynomial exponential remainder for truncated Eisenstein families

`Langlands.Global.localTruncatedEisensteinFamilyRemainderPolyExp` proves
`LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`. On a compact set of
parameter pairs with equal central components, the difference \(J(T)-M(T)\) at
each pair with nonvanishing main-term denominators has a polynomial exponential
expression in \(T\). The finite set of possible real parts of its exponents,
the degree budget, and the truncation threshold are uniform on the compact set.

The Lean proof applies `localTruncatedEisensteinFamilyRemainderPolyExpReductionStatement`
to `Langlands.Analysis.polynomialExponentialLimit` (Lapid's Lemma 1),
`localTruncatedEisensteinFamilyRemainderGeneralPosition`, and
`localTruncatedEisensteinFamilyL2Continuity`.

The general-position theorem supplies the \(J-M\) expansion after the limit in
the regularizing parameter \(\omega\). The reduction then enlarges the compact
parameter set within the locus of equal central components so that each pair
with nonvanishing denominators can be approached by general-position pairs with
uniform bounds. For each sufficiently regular \(T\), \(L^2\) convergence of
the two truncated families gives convergence of their inner product \(J(T)\),
and continuity at the nonvanishing denominators gives convergence of \(M(T)\).
The coordinate form of Lemma 1 applies to the pointwise limit of \(J(T)-M(T)\)
and preserves the real exponent set and the degree budget.
[Reduction and limit argument](AdelicTruncatedEisensteinFamilyRemainderPolyExpReduction.md)

The two limits follow §7, pp. 323–325, of E. Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, in *On Certain
L-Functions*, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`. Lemma 1 is in §4,
p. 316.
