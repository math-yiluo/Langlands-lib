# Proof of the compact intertwiner trace formula

The proof expands \(\operatorname{tr}(\tau(k^{-1})S)\) as the sum of the
\(i\)-th coordinates of \(\tau(k^{-1})S e_i\). It uses
`averageIntertwiner` to write the corresponding summand of the operator as
an average into the intertwiner space followed by evaluation at \(S e_i\).
The ranges of the evaluation maps span a finite-dimensional Hilbert
subspace. Compressing through this subspace proves trace class and expresses
the operator trace as a finite-dimensional linear trace.

The proof reverses the order of the factors in each summand of the compressed
trace. On an intertwiner \(f\), their sum evaluates at \(a\) to the average
of \(\sigma(k)(C f)(\tau(k^{-1})a)\). This integrand is constant by equivariance.
Probability normalization gives \(C f\), so the trace is \(\operatorname{tr} C\).
The scalar coefficient averages are continuous on a compact domain, and the
weak integral calculation identifies the resulting operator with the
vectorwise Bochner integral.

The character expansion implements the compact trace calculation in Labesse,
*Pseudo-coefficients très cuspidaux et K-théorie*, §7, proof of Proposition 12,
printed p. 615.
