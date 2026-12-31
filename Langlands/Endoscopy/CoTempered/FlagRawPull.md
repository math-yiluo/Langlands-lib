# Returning one integral to the original Levi

This is the inverse change of coordinates for individual entries in the flag calculation of AGIKMS, Theorem 6.5.1, p. 114. Suppose that the partial lift \(x\) transports \(P,Q\) to \(U,W\), with the representation at this step equal to \(x\pi\). For an operator \(T\) from \(U\) to \(W\), `pullEntry` takes \(L_Q(x)^{-1} T L_P(x)\) on the original two parabolics.

If \(x\) belongs to the compact subgroup, the two translations preserve flatness. `pullEntry_meromorphic` applies the flat expansion for \(T\) to the translated input and translates its finitely many output families back. This leaves the denominator and the analytic coefficients unchanged.

For `pullEntry_realizes`, assume that conjugation by the lift induces a homeomorphism of the radical quotients and that \(T\) realizes the integral for the pushforward measure. The translated input evaluated at \((xyx^{-1})xg\) has value \(f(yg)\). Inverse translation evaluates the output at \(xg\). The Levi isomorphism preserves the smooth dual tests, and the change of variables in these weak integrals gives the desired formula for the original measure. This calculation does not require a compact representative.
