# Compact conjugator support on regular elliptic sets

Let \(A\) be a finite-dimensional semisimple algebra over a
characteristic-zero nonarchimedean local field, with its module topology. For a compact set of
regular elliptic points \(K\subset A\) and a Schwartz–Bruhat function
\(f\) on \(A\), `ellipticConjugatorSupport` gives a compact set of classes
in the quotient of \(A^\times\) by its center. For every \(Y\in K\), this
set contains every class \(q\) with \(f(q^{-1}\cdot Y)\ne 0\).

At a regular elliptic point \(X\), the commutator image and the
centralizer fill the ambient algebra. The strict submersion theorem
therefore supplies a neighborhood of \(X\) in the conjugation image of
a small centralizer neighborhood and a compact group neighborhood of
the identity. The Cartan test majorant confines all conjugators of the
slice points to the inverse image of a compact orbital subset in the
left stabilizer quotient. The regular orbit embedding and compactness
of the elliptic stabilizer modulo the center make this set compact in
the central quotient. Multiply it by the compact set of unit-coordinate
classes and take a finite union over the compact parameter set.

`integrable_ellipticFourierAverage` applies this control to the
Fourier transform of the test used to evaluate the distribution.
The transform uses a nontrivial continuous unitary additive character,
a symmetric nondegenerate invariant pairing and additive Haar measure.
The outer Borel measure on the full center quotient is finite on compact sets.
Transposing the inner Fourier pairing puts the test with regular elliptic
support outside that transform. The resulting joint integrand is
continuous and supported in a product of compact sets, so its inner
integral is integrable on the central quotient.

This adapts the absolute convergence in Harish-Chandra's *Admissible
invariant distributions on reductive p-adic groups* (1999), §1.5,
Lemma 1.15, printed p. 11. That proof transposes the pairing for Haar
averaging on the split-center quotient, with the test supported in one
regular elliptic Cartan saturation. The inverse-conjugation expression
also appears in §1.6, Lemma 1.19, printed p. 13.
