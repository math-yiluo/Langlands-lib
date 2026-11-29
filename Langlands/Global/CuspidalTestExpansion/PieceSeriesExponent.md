# Affine labels of a Bruhat contribution to an Eisenstein constant term

Let a standard Bruhat piece over a number field have source \(P_I\), target
\(P_J\), smaller source \(P_{I_1}\) and smaller target \(P_{J_1}\). The
Iwasawa compact subgroup \(K\) serves the composite \(P_{I_1}\to P_I\to G\),
so \(G(\mathbb A)=P_{I_1}(\mathbb A)K\). Use a retraction \(\pi\) from
\(P_{J_1}\) onto its Levi and the inclusion \(J_1\le J\). The contribution
`cosetSeries` sums the intertwining integral of \(C_{I_1}\phi\) over
\(P_{J_1}(F)\backslash P_J(F)\), with the Iwasawa twist at
\(\lambda|_{P_{I_1}}\).

`PieceSeriesExponentExpansionStatement` assumes that \(C_{I_1}\phi\) is
continuous and left invariant under \(U_{I_1}(\mathbb A)M_{I_1}(F)\).
It has a supplied expansion by continuous, left
\(U_{I_1}(\mathbb A)\)-invariant functions with raw labels \(\eta\) in
a finite set and polynomial orbits of degree at most \(k\).
The intertwining integrand is integrable at every base point and the
coset series is summable at every base point. These are the convergence
inputs to this step. The result uses the original finite set and the
same degree bound \(k\), with raw labels along \(P_J\)
\[
 \left. W(\lambda|_{P_{I_1}})\right|_{A_J}
 + \left. W(\eta-\rho_{I_1})\right|_{A_J} + \rho_J .
\]
Here \(W\) is pullback through \(\pi\), the inverse Weyl conjugation of the
Levis and the Levi inclusion of the smaller source.

The proof transports the input expansion through the integral by
`pieceIntegral_exponentExpansion`. Right translation of the radical
quotient and rational Levi conjugation show separately that the whole
integral is invariant under \(U_{J_1}(\mathbb A)\) and \(M_{J_1}(F)\).
The group they generate contains \(P_{J_1}(F)\). Summability of a complex
series implies summability of its norms. These facts let
`rationalCosetSumExponentExpansion` restrict the labels to \(A_J\)
and sum the components. In universe zero the half-modulus restriction
sends \(\rho_{J_1}\) to \(\rho_J\), giving the stated affine expression.

This combines the intertwining and rational summation steps of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
(6.17) and its proof, printed pp. 208–209. Subtracting \(\rho_J\) gives
the normalized label in Lapid, *On the asymptotic inner product of
truncated Eisenstein series*, Proposition 4 and (13), printed pp. 321–322.
The degree bound is preserved as in Delorme, *On the spectral theorem
of Langlands*, §4.1, (4.4).
