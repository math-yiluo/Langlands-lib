# Main part and remainder as sums of Bruhat summands

`Langlands.Global.eisensteinPartsBruhatIdentification` proves
`Langlands.Global.EisensteinPartsBruhatIdentificationStatement`. For a fixed outer
standard parabolic \(Q\) and its Bruhat data, it gives a source threshold such that
both equalities hold for every parameter regular at that threshold. The main part
of the finite Eisenstein family is the weighted sum over the cells with source
intersection \(P\), and the remainder is the weighted sum over the complementary cells.
[Statement](AdelicEisensteinPartsBruhatIdentificationStatement.md)

The proof identifies the finite simple-root labels with the canonical standard
indices. It compares their torus restriction maps by composing the two torus
inclusions into \(P_S\) with the monomorphism \(P_S\to G\). This expresses both
regularity and reducedness in the common simple-coroot inequalities. A
zero-threshold regular parameter supplies the open-face point needed for
`sum_reduced_eq_sum_fullSource`.

For each matched label and full-source cell, `exists_threshold_fullSourceSummand_eq`
uses the prescribed coefficient expansion and the agreement with the intrinsic
relative series to identify their summands above a threshold. The proof bounds
these thresholds over the finite product of the parameter labels and the cells.
It applies `sum_reduced_eq_sum_fullSource` to these identities and uses equality of
filter membership to recover the main-part sum in the statement.
[Weyl parameter matching](AdelicFullSourceWeylCellParameters.md),
[individual cell identity](AdelicFullSourceBruhatCellIdentity.md)

`exists_threshold_constantTerm_eisenstein_sum` gives the total constant term of
the finite combination. It chooses a common threshold for the single-form
Bruhat formulas `standardBruhatConstantTerm` and the continuity of the Eisenstein
series from `exists_continuous_eisensteinSeries`. Continuity and left rational
invariance give integrability of each constant-term integrand on the compact
quotient \(U_Q(F)\backslash U_Q(\mathbb A)\).
`constantTerm_finset_sum` then brings the finite linear combination outside the
integral. Interchanging the two finite sums puts the cells on the outside.
[Linearity of constant terms](AdelicEisensteinFamilyLinearity.md),
[standard Bruhat constant term](AdelicStandardBruhatConstantTerm.md)

The final threshold is the maximum of the bound for the matched cells, the
threshold for the total constant term, and the threshold at which the given family
equals the finite combination. The remainder is defined by subtracting the main
part from this total. `Finset.sum_filter_add_sum_filter_not` splits the total into
the full-source sum and its complement, and subtraction cancels the full-source sum.

E. Lapid, *On Arthur’s asymptotic inner product formula of truncated Eisenstein
series*, Clay Math. Proc. 13 (2011), §6, Proposition 4 and (12), printed pp. 321–322
(volume PDF pp. 330–331). The retained source is
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, with SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
