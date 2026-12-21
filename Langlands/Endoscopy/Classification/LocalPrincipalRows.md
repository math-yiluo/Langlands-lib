# Measured Levi rows from ambient representatives

`PacketTable.GLComparison.ofRows` takes the ordinary parabolics and their
constant terms, the twisted cuts, and the measured ambient rows of a
principal comparison. For each Weyl label it uses the equations of all
Levi rows restricting to an ambient row through the two given charts, in
the sense of `PrincipalCuts.Row.Restricts` in
`LocalPrincipalGeometricInduction`. Thus membership itself supplies the
witness required in `PrincipalData.FactorDescent`. This choice gives tests
for matching on the locus accessible by restriction. Its adequacy for
Jacquet descent requires a separate coverage argument.

`PrincipalCuts.MeasuredRowsStatement` gives a sufficient condition for a
specified ambient row $S$ to supply such a Levi row. Both Levi groups must
be second countable with right invariant Haar measure. `Row.Adapted` asks
for distinct points on each of the two finite lists, and for the following
conditions.

* Each ambient representative has the form $j(m)$, with its whole twisted
  centralizer contained in the Levi image. The Levi orbit map on the
  quotient by the full centralizer of $m$ is proper. The unipotent
  commutator has the Jacobian property in `ParabolicChart.Jacobian`.
* Relative transfer data for the two groups are given on the ambient
  source index set, with the prescribed ambient factor. The roots and
  pairings satisfy the restriction conditions in
  `SimultaneousTransfer.LeviBifactor`.

The conclusion is existence of a measured Levi row restricting to $S$.
In particular it includes the centralizer Haar normalizations, convergence
on all Schwartz–Bruhat tests and the transfer data on the actual Levi
index set. An empty source list is allowed.

The mathematical construction uses equivariance and the closed embedding
of the chart to identify the two centralizers. Pull the subgroup measure
back along this isomorphism. Apply `QuotientIntegration.compatibleMeasureExists`
to obtain the compatible quotient measure, and
`SimultaneousTransfer.weightedIntegrable` for convergence. For ambient
discriminant multiplier $d$, half modulus $r(m)$ and commutator Jacobian
$a$, the Levi multiplier is $d/(r(m)a)$. Both factors of the denominator
are positive. The distinct points allow the two lists to be reindexed by
the resulting finite sets of Levi orbits. Use the ambient factors on the
corresponding source indices. The equality of relative factors in
`Bifactor.LeviBifactorStatement` gives the Levi ratio law.

This internal construction implements the restriction of normalized
orbital data used in parabolic transfer. Its motivation is the comparison
of discriminants and transfer factors in Xu, arXiv:1504.08364, Appendix C,
and the Levi terms of Xu, *On Mœglin's parametrization of Arthur packets
for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, (A.2). The statement
does not assert that a particular ambient system has adapted representatives
for every required class, or identify these equations with the whole
Levi transfer relation.
