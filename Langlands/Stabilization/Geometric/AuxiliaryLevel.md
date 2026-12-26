# Applying (10.11) to a proper auxiliary group

James Arthur, *A stable trace formula I. General expansions*, §10, pp. 138–139,
rewrites (10.12) as a weighted sum over the proper elliptic data at \(V\).
He then replaces each difference for \(\widetilde G'\) by the proper Levi
part of its stable orbital expansion. `AuxiliaryLevelStatement` isolates this
second step for one datum. It derives the substitution from the smaller
coefficient formula (10.11) and the pairing of forms using §8, Corollary 8.2
and (8.9).

Use the quasi-split auxiliary group specified by the datum \(e\), with its
central extension, character, tests and distribution basis. `Uses` identifies
the lower coefficients at \(V\) with the stable restrictions of its residual
coefficients. At \(S\), `Carries` requires the same identification after
transport of the stable basis by equality of coefficient settings. `Fits`
specifies a common choice of enlarged setting, product, unit and coefficients
for the transfer calculation and the smaller expansion. This formulation
uses a fixed auxiliary realization at both levels.

Assume `EndoscopicLevelFormsStatement`, restriction of orbital and stable
distributions to constant terms, discreteness of the extended stable indices,
orbital coverage and vanishing outside the stable orbital set on the
auxiliary group. Assume (10.11) there for each extended stable index and all
sufficiently large \(S\), using quasi-split Levis and the indicated unramified
coefficients. Fix the transferred test \(g\) on \(V\) before enlarging \(S\).
For all sufficiently large \(S\supseteq V\), require the support, product and
elliptic hypotheses in `EvaluationInputs` and `StableInputs`, and
`EllipticAt` for the full auxiliary group. The last condition gives elliptic
vanishing off the stable set at admissible indices and admissibility of each
extended elliptic index meeting \(g\otimes u'\).

For every compatible system of matched tests and unit transfers
`LevelTransfers` with component \(g\), and any specified constant terms of
\(g\) satisfying these conditions, the difference `gap e` equals
`stableProper` for the auxiliary group. Its Levi weights are the ratios of
the Levi Weyl orders to the auxiliary group Weyl order. The factor
\(\iota(G,G')\) is applied only when summing these differences over data.
