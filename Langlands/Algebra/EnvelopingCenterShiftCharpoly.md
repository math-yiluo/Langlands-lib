# Polynomial annihilator of a shifted central element

Module `Langlands.Algebra.EnvelopingCenterShiftCharpoly`. The theorem
`envelopingCenterShiftCharpoly` proves `EnvelopingCenterShiftCharpolyStatement`.

Fix a central element \(z\) of the complex enveloping algebra \(U\) of a complex Lie
algebra \(L\), and a complex algebra map \(\pi\) from its centre to a finite-dimensional
commutative algebra \(D\). The theorem constructs a monic polynomial \(q(X)\) with
coefficients in the multivariate polynomial ring with variables indexed by \(L\).
For a linear form \(\mu\) vanishing on brackets, specialize the variable at \(Y \in L\)
to \(\mu(Y)\). The resulting polynomial \(q_\mu\) annihilates
\(\pi(\operatorname{centerShift}_\mu(z))\). If that image equals \(1\) at a particular
\(\mu\), then \(q_\mu(0)\) is nonzero there.

The proof represents each shifted enveloping element by a tensor of the polynomial ring
with \(U\). The representative of a generator \(\iota(Y)\) is
\(1\otimes\iota(Y)+X_Y\otimes 1\). The induction through the tensor algebra quotient
uses addition and multiplication of these representatives. A scalar linear map on \(U\)
then gives a polynomial by applying the functional on the enveloping factor of each pure
tensor. This is `exists_mvPolynomial_shift_apply`.

Choose a basis of \(D\). Each entry of the matrix of left multiplication by \(\pi(w)\)
is a linear functional of the central element \(w\). Extend these functionals to \(U\)
and apply the polynomial representation to \(z\). The characteristic polynomial of the
resulting polynomial matrix is \(q\). `Matrix.charpoly_map` identifies its specialization
with the characteristic polynomial of left multiplication by the shifted image.
`Algebra.aeval_self_charpoly_lmul` gives annihilation in \(D\). When the image is \(1\),
left multiplication is the identity and the constant coefficient is
\((-1)^{\dim_{\mathbb C} D}\).

This is an algebraic step for the orthogonality argument in Delorme, *On the spectral
theorem of Langlands* (2023), §4, (4.6). It gives a polynomial relation in a single fixed
central operator for a family of varying infinitesimal characters.
