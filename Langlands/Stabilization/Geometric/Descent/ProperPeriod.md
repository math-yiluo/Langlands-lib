# Projection of the proper contribution

Arthur, *A stable trace formula II*, §2, pp. 23–24, derives (2.6) and
(2.7) from (2.5) by induction in the expansion of *A stable trace
formula I*, §7, (7.5). Here both settings of every pair use a single
solution of the simultaneous coefficient recursion.

`Covered` requires the children on both sides to occur among the cases
of the induction hypothesis. `InvariantPeriods` is (2.5) for every pair,
including its transfers. The translated tests on auxiliary groups
incorporate the factors from transfer, so the remaining multiplier
throughout is \(\zeta_S(z)\). Each integral uses the same Haar measure
on the central quotient, with pointwise descent and integrability.

`proper_matching` expresses the proper block sum using an arbitrary
reindexing and matching family. The basis matching identity makes the
choice of representatives immaterial. `proper` proves projection of
this sum recursively. The first group's induction rank drops at every
proper transfer, including the equal-dimensional quasi-split case.
For each child pair the recursive result and invariant projection give
projection of its residual by subtraction. `lower_residual` converts
both residuals to the stable terms in the parent expansion. This is
where the proof uses Global Theorem 1 under the strict scope of II,
p. 15. Reindexing and finite weighted summation finish the induction.

`endoscopic` gives (2.6) on the given pairs by the definition of the
endoscopic form in each case. `stable` gives (2.7) for the quasi-split
residual by subtraction. The family of pairs, closure under matching,
invariant projection, coverage, smaller induction hypothesis and
coefficient system inputs are explicit assumptions. These results do
not assert the existence of the test lifts or the transfer comparison.
