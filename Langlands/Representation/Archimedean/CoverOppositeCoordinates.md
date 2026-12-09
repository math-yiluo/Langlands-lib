# Opposite unipotent coordinates on a finite central cover

Negating the chosen regular split element exchanges the positive
and negative restricted roots. Thus `oppositePair` has nilradical
equal to the opposite nilradical of the original pair.
For a minimal pair, `coverOppositeExpHomeomorph` applies the lifted
nilradical exponential homeomorphism to this opposite pair.

The split component centralizes itself and preserves every
restricted root space under the adjoint action. Its restriction to
the opposite nilradical gives `oppositeDilation`. Conjugation by a
lifted split exponential acts through this linear map in the
opposite logarithmic coordinates, by `coverExp_adjoint`.

The proof of `exists_norm_oppositeDilation_le` chooses a basis of
eigenvectors of the commutator with the negated regular element,
whose eigenvalues are positive. Split time \(s\) multiplies the
basis vector of eigenvalue \(\mu\) by \(e^{-s\mu}\), by the
semiconjugation identity for the exponential. The minimum of the
positive rates and the finite-dimensional norm comparison give
uniform contraction for \(s\ge 0\). These are the opposite-sign
coordinates for the contraction in Bernstein and Krötz,
*Smooth Fréchet Globalizations of Harish-Chandra Modules*,
§12.1.4.
