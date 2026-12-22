# Rational norm classes after changing representatives

`PrincipalCuts.NormRowsStatement` links the rows constructed from
`Rational.MatchingData` in `AubertPacketRows` to the geometric criterion of
`LocalPrincipalNormIncidence`. It is a consequence of the rational matching
and covariance conditions in `SimultaneousTransfer.MatchingRows` and the
closure operation in `AubertRepresentatives`. The application is to the
comparison of classes and factors under central translation in Xu,
*On the cuspidal support of discrete series for p-adic quasisplit Sp(N) and
SO(N)*, Appendix C.

Use the inverses of the two orbit charts to read packet coordinates as
rational points. `OrbitChart.sourceModel` uses compatibility of the chart
with the twist. `OrbitChart.targetModel` uses the identity automorphism.
Start with the fixed rows for the given matching datum, push them into the
packet coordinates and allow all changes of representatives in `saturation`.
For every resulting row there is a strongly regular target $\delta$ for which
the row is `OverNorm`. Moreover,

* the source list represents each rational twisted orbit of the matching
  locus at $\delta$ exactly once,
* the target list represents each rational orbit in the geometric conjugacy
  class of $\delta$ exactly once, and
* at a source entry with rational point $p$ the complex value of the factor
  equals `N.twistRoot` times the extension by zero of the transfer factor
  at $(\delta,p)$.

The nonzero matching coefficient is read in the normalization for integrals
on the full centralizer. These assertions hold for given matching data,
including when the source locus is empty. They concern changes of rational
representatives and leave comparison under Levi central translation open.
