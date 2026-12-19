# Integral exponential pairs for a reductive model

`hyperspecialExponential` proves `HyperspecialExponentialStatement`, the
integral-point criterion from Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.1, p. 141, in the exponential graph formulation. Given
a topologically nilpotent \(X\) and a point \(g\) satisfying the exponential
series identity in every algebraic matrix representation, it proves
\[
  X\in\Lambda \quad\Longleftrightarrow\quad g\in M(\mathcal O_F)
\]
for the Lie lattice \(\Lambda\) of the supplied reductive integral model
\(M\). The result concerns given pairs and makes no existence assertion
for the graph.

The proof joins two characterizations of \([X,\Lambda]\subseteq\Lambda\).
`IntegralExponential.mem_hyperspecialLattice_iff` identifies this condition
with membership of the topologically nilpotent tangent in \(\Lambda\).
`IntegralExponential.bracket_iff_integral` identifies the same condition
with integrality of \(g\). The latter comparison uses exponential series
in the adjoint representation and in dimension one, so the only positive
dimension required for the matrix estimate is bounded by the Lie
dimension. The case of zero Lie dimension uses the zero tangent directly.
