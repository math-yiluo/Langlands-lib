# Real exponent signs of square-integrable inducing forms

Fix a standard parabolic family over a number field in universe zero.
The maximal compact \(K\) serves the minimal standard parabolic and
its intersections with the standard Levis are maximal compact. The
automorphic data use a closed matrix representation and a smoothness
presentation of the ambient group. Let \(\phi\in A^2_{P_I}\) in the
sense of `IsSquareIntegrableInducedForm`.

For \(Q\le I\), `SquareIntegrableInducedExponentSignsStatement` tests a
nonzero function in the complex span of positive split translates of the
ordinary constant term \(C_Q\phi\). If this function has unnormalized
generalized exponent \(\eta\) on \(A_Q\), the real part of
\((\eta-\rho_Q)|_{A_Q}\) is a finite sum
\[
 \operatorname{Re}\bigl((\eta-\rho_Q)|_{A_Q}\bigr)
    = \sum_j c_j\,\alpha_j|_{A_Q},
 \qquad \alpha_j\in I,\quad c_j\le 0 .
\]
The simple relative roots in \(I\) are those of the inducing Levi.
The half modulus uses the ambient parabolic \(P_Q\). The sum admits
the empty set of terms. Span membership and the nonzero condition
ensure that the label arises from the given inducing constant term.
This file states the implication.

The sign input in Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, Lemma 6, printed p. 322, is the strictly negative
expression in the simple roots of \(M_I\) restricted to the smaller
split component. The proposition retains the nonpositive conclusion
needed for the norm bound. In the classical argument one considers the
normalized Levi slices \(m\mapsto\delta_{P_I}(m)^{-1/2}\phi(mk)\) as in
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*,
I.2.17, pp. 37–38. The real-part assertion uses I.4.11,
pp. 74–77, for the cuspidal exponents of square-integrable slices with
unitary central characters. To pass to an exponent of an ordinary
constant term, one uses its nonzero cuspidal contribution at a smaller
parabolic, transitivity of constant terms and restriction to \(A_Q\).
The ambient normalization subtracts the half modulus of \(P_I\) and
the relative half modulus in its Levi, whose product is the half
modulus of \(P_Q\).
