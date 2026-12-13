# Exceptional socles in the rank-two principal series

`KPRankTwoExceptionalTransferStatement` is an internal sufficient condition for
the principal series part of the rank-two local correspondence. It uses the
untwisted rank-two cover over a nonarchimedean local field of characteristic
zero, with the primitive root, Hilbert pairing (in either convention), Steinberg
data, local splitting and faithful coefficient character of
`KPRankTwoPrincipalSeriesStatement`.

Write $\nu$ for the residue-normalized absolute value. Let $P$ be a genuine
principal series datum whose ordered parameter is
$(\eta\nu^{1/2},\eta\nu^{-1/2})$ or its reverse, where $\eta$ is a smooth
character trivial on $\mu_n$. The statement asks for irreducible socles in the
genuine induction of $P$ and the ordinary normalized induction of that ordered
parameter, related by `IsKPCharacterLift`. Each socle is meant in the strong
sense that every irreducible embedding into the induction has the same image.
If the genuine socle is essentially square-integrable modulo the centre for
every Haar measure on the central quotient, the ordinary socle must be
essentially square-integrable. This module states this transfer condition
without proving it.

## Why these two orders suffice

`rankTwoPrincipalSeries_of_exceptionalTransfer` assumes the condition together
with `KPMetaplecticCorrespondenceStatement`, `KPGoodRegularSupportStatement`,
`KPCoverInducedCharacterFormulaStatement` and `KPCharacterLocalIntegrabilityStatement`.
It proves `KPRankTwoPrincipalSeriesStatement` as follows.

* For a nonquasicuspidal genuine source, `rankTwo_source_dichotomy` gives a
  full principal series with irreducible ordinary transfer or an exceptional
  embedding. In the first case `exists_nonsupercuspidal_lift_of_rankTwoPrincipalSource`
  supplies the lift and excludes essential square-integrability. In the second,
  `exists_rankTwoExceptionalPair` recovers the common twist. Its restriction to
  the roots of unity is that of either parameter, hence trivial. The embedding
  identifies the source with the specified socle via the canonical socle. The
  proof transports the lift and uses the same smooth twist across this
  equivalence to transport square-integrability for each measure.
* For a nonsupercuspidal ordinary target admitting a lift,
  `rankTwo_target_dichotomy` gives an ordinary principal series or an
  exceptional embedding. The nonexceptional case uses
  `IsRankTwoPrincipalTarget.exists_nonquasicuspidal_lift`. In the exceptional
  case `IsRankTwoExceptionalTarget.parameters` either gives the square-character
  alternative directly or allows `exists_rankTwoParameter` to realize both
  characters in a covered torus datum. The given target is then equivalent to
  the ordinary socle, so the matching genuine socle lifts to it.

In both exceptional cases the embeddings in `IsRankTwoPrincipalSubpair`
transfer the prescribed central characters. Evaluation on unipotent
coinvariants excludes an ordinary supercuspidal subrepresentation and
normalized Frobenius reciprocity excludes a genuine quasicuspidal one.
