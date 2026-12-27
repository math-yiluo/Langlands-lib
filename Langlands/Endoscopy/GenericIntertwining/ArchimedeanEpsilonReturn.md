# Returning directions and reflected epsilon factors

For three chambers \(i,j,k\), write \(C_{ij}\) for the directions
positive at \(i\) and negative at \(j\).
`RootArrangement.Labeling.returns` is the subset \(T\) of \(C_{ij}\)
positive again at \(k\). For any commutative monoid valued function \(f\),
`prod_crossings_returns` gives
\[
 \prod_{\alpha\in C_{ij}} f(\alpha)
 \prod_{\alpha\in C_{jk}} f(\alpha)
 =
 \prod_{\alpha\in C_{ik}} f(\alpha)
 \prod_{\alpha\in T} f(\alpha)f(-\alpha).
\]
The proof splits each crossing set according to the sign at the remaining
chamber. Negation matches the two contributions of each returning direction.
No cancellation or nonvanishing assumption on \(f\) is needed.

`WallBlock.SelfDualScale` imposes \(c^2=|a|\) for real blocks and
\(c=\|a\|\) for complex blocks, in the conventions of `archimedeanProduct`.
`WallBlock.detMinusOne` multiplies the determinants of the real blocks
or the complex characters evaluated at \(-1\). The two reflection
identities in `archimedeanProduct` give `WallBlock.epsilon_pair` at
\(1/2+z\) and \(1/2-z\).

For a graded spectrum \(L\), `shiftedUnit` lifts `shiftedEpsilon` to
\(\mathbb C^\times\). Under `SelfDualScales`, `shiftedUnit_pair` proves
\[
 E_L(z) E_{L^\vee}(-z)=\operatorname{detMinusOne}(L).
\]
Indeed, duality preserves the grade \(m\) of a term and replaces its
block by its dual. Induction on the list pairs the two epsilon factors
with arguments \(1/2\pm mz\). The resulting product is independent of
the complex twist, including points where an associated L-factor has a pole.
