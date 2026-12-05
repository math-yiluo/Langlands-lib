# Orthogonality of norm-windowed coefficients on distinct representations

Let \(F\) be a finite extension of a nonarchimedean local field \(K\). Let
\(\pi\) be an irreducible supercuspidal representation of
\(\mathrm{GL}_n(F)\), \(0 < n\), and let \(\rho\) be a smooth irreducible
representation of \(\mathrm{GL}_n(F)\). For \(k > 0\) let \(w_k\) be the
norm determinant window, the indicator of the \(g\) with
\(\operatorname{ord}_K N_{F/K}(\det g) \in \{0, \dots, k-1\}\). Let
\(z \in F^\times\) be a scalar whose scalar matrix has norm determinant order
\(k\), and assume that
\(\pi\) and \(\rho\) act on the powers of the scalar matrix \(z\) by one
common character. If \(\pi\) and \(\rho\) are inequivalent, then for every
vector \(v\) and smooth functional \(\ell\) of \(\pi\), the norm-windowed
inverse coefficient \(g \mapsto w_k(g)\,\ell(\pi(g^{-1})v)\) acts by zero on
\(\rho\), for every Haar measure on \(\mathrm{GL}_n(F)\). This is
`integratedAction_normWindowCoefficient_eq_zero`. Both irreducibility
hypotheses are used: Schur's lemma is applied to the pair \((\pi, \rho)\).

## Proof

For a fixed smooth functional of \(\pi\), integrate its windowed inverse
coefficient as the vector \(v\) varies. Acting on a fixed vector of
\(\rho\) defines a linear map from the space of \(\pi\) to the space
of \(\rho\). To show that it intertwines the actions, compare the two
integrals after applying a linear form. The product of coefficients is
periodic under the powers of the scalar defining the width of the window,
because the two central characters agree on those powers. Translation
preserves its window integral by the fundamental-domain formula.
Since \(\pi\) and \(\rho\) are irreducible and inequivalent, Schur's lemma
makes the resulting intertwining map zero.
