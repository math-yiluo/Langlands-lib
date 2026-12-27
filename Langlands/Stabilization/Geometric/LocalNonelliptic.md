# The locally nonelliptic case of the supplementary distribution

The local datum of a globally elliptic \(M'\) can fail to be elliptic.
The reduction here follows Arthur, *On the transfer of distributions:
weighted orbital integrals*, pp. 62–66, proof of Theorem 7.1(b′), in
the case \(E=E^0\) and \(\mathfrak a_M\subsetneq\mathfrak a_R\).
This is the case relevant to the remark after Lemma 2.3 in *A stable
trace formula III*, p. 26, and the supplementary row on p. 30.

`NonellipticDescent` records a choice of proper \(R\) in \(M\) realizing
the larger split component, with a local elliptic datum \(r\) of \(R\).
The hypotheses include the following identifications and expansions.

* `transport` changes auxiliary coordinates on stable geometric
  distributions. Its transfer through \(r\), induced along \(R\subset M\),
  equals transfer through the given datum. `Ordinary` applies the invariant
  descent formula (4.5), p. 43, to this induced distribution.
* Each proper ambient parameter in the finite sum has a smaller target
  and a stable row. `stable` expresses its transferred row by stable descent
  (7.3), as used in (7.6). The columns use the ordinary constant terms
  on the ambient source after transfer. The coefficients are `descentE`
  with the full fixed dual centres of (7.1). Finite support is included in
  the presentation, as in Lemma 5.2(i), p. 52.
* At a nonzero ordinary coefficient, `lifts` supplies the fibre
  description (7.7)–(7.8) on the contributing indices. It identifies the
  sum of the lower terms, each taken once, with the corresponding
  `AmbientTransfers.individual` in the lower auxiliary coordinates.
  Thus this input includes the normalization of the lower stable sum
  and the absence of an extra lower supplementary term at (7.9).
  `compatible` matches the lower transfer on \(R\).
* `Equations` uses (5.3)–(5.4), p. 50, with positive supplementary
  multiplicity. It takes the quasi-split identity on the transferred
  argument as a defining equation.

These are hypotheses on the supplied rows, including singular geometric
arguments. The cited argument on regular classes motivates the formulas.
This module does not derive their singular versions from the regular ones
or construct the split components and parameter fibres.

For a fixed column, put \(k=[Z_M\cap Z_L:Z_G]\) in fixed dual centres.
`ParameterLifts.regroup` sums the \(k\) identical lifts of each lower
summand and cancels \(k\) against the denominator of \(d/k\).
`regroup` applies `descentGeometryLaws` to obtain exactly this quotient.
For \(d=0\) both sides vanish independently of the fibre data.
In particular `ambient_zero` rules out the ambient term using strict
inclusion of the split components.

`properSum_eq` exchanges the two finite sums and applies this computation
under each transposed constant term. For \(d\ne0\),
`InducedDiagram.prior_of_d` gives strict precedence. The earlier comparison
then gives `individualDifference_zero` on the transported row. This turns
the regrouped sum into ordinary descent, without a comparison at the
original triplet. Substitution in the two defining equations and cancellation
of the positive multiplicity prove `supplementary_zero` as an equality of
linear maps on all stable geometric distributions.
