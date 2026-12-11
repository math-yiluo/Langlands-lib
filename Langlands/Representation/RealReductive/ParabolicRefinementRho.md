# The exponents of a parabolic refinement

For a parabolic pair \(P\) and an inner parabolic pair \(Q\) of its
zero Levi, `ParabolicPair.parabolicRefinementParameter` transports the sum of
the spectral parameters \(\nu_Q\) and \(\nu_P\) to the split part of
the refinement \(P'\) using the split addition equivalence.
`ParabolicPair.rho_refinement` proves the corresponding formula for
the normalization exponent.
\[
  \rho_{P'}(X+Y) = \rho_Q(X)+\rho_P(Y),
  \qquad X\in\mathfrak a_Q,\quad Y\in\mathfrak a_P,
\]
These formulas give the exponents for induction in stages in Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter VII,
§2, equation (7.5).

Addition identifies \(\mathfrak n_Q\oplus\mathfrak n_P\) with
\(\mathfrak n_{P'}\). In these coordinates the adjoint action of
\(X+Y\) is the product of the action of \(X\) on \(\mathfrak n_Q\)
and the action of \(X+Y\) on \(\mathfrak n_P\). The outer split
component centralizes \(\mathfrak n_Q\) because that nilradical lies
in the zero Levi of \(P\). Conjugacy preserves the trace, and the
trace of an endomorphism acting separately on two summands is the sum of
their traces. The Levi trace formula computes each trace as twice
the corresponding half-sum evaluated at the split projection. The
outer projection of \(X+Y\) is \(Y\), since \(X\) belongs to the
zero Levi.
