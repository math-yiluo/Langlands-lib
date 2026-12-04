# Reflected holomorphic multipliers and Hilbert completion

`reflectedMultiplier` is the involution \(f^\ast(z)=\overline{f(-\bar z)}\).
`reflectedMultiplierSquareRoot_spec` assumes that \(f\) is holomorphic on a
reflection-invariant open set \(D\), that \(k > 0\), and that \(|f| < k\) on \(D\).
Then `reflectedMultiplierSquareRoot` is the principal square root \(g\) of
\(k^2-f^\ast f\). The real part of its radicand is positive on \(D\). The
logarithm on the slit plane makes \(g\) holomorphic on \(D\), fixed by the
involution and bounded by \(2k\). Moreover \(f^\ast f+g^\ast g=k^2\) on \(D\).

`norm_multiplier_le_of_sum_star_mul` concerns an algebra \(R\) acting on a subspace
\(D\) of a complex inner product space, compatibly with adjoints:
\(\langle \rho(a)x, y\rangle = \langle x, \rho(a^\ast) y\rangle\). Suppose
\(a^\ast a + b^\ast b = k^2 \cdot 1_R\) for some \(b \in R\) and \(k \ge 0\). Taking the
two inner products gives \(\|\rho(a)x\|^2 + \|\rho(b)x\|^2 = k^2\|x\|^2\), so
\(\|\rho(a)x\| \le k\|x\|\).

`exists_multiplierExtension` assumes that \(D\) is dense in a Hilbert space and
that every \(a \in R\) has such a certificate: some \(k \ge 0\) and \(b \in R\) with
\(a^\ast a + b^\ast b = k^2 \cdot 1_R\). Each acting element then extends to a
bounded operator. Uniqueness on the dense subspace gives the algebra laws, and
the adjoint identity extends by continuity in the two Hilbert variables. Every
such identity gives the corresponding operator norm bound \(\|T(a)\| \le k\).
The certificate must lie in the acting algebra. Bounded holomorphic multipliers
alone do not suffice: on \(|\operatorname{Re} z| < 1\), polynomials in
\(u(z) = e^{z^2}\) acting diagonally by \(p(n)\) on finitely supported sequences in
\(\ell^2\) form an adjoint-compatible action, and \(u\) has no bounded extension.

These are the square root and completion steps in Langlands, *On the
Functional Equations Satisfied by Eisenstein Series*, §6, (6.a) and the
discussion immediately following it, pp. 94–95
(`langlands-1976-functional-equations-eisenstein-series`). There the
componentwise square root satisfies the same compatibility equations as the
original family, so it belongs to the acting algebra and supplies the
certificate.
