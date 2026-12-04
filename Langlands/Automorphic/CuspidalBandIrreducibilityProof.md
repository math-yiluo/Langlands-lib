# Irreducibility of the cuspidal determinant-band completion

`cuspidalBandIrreducibility` proves `CuspidalBandIrreducibilityStatement`.
The completion embeds the nonzero algebraic cuspidal realization densely and
injectively. Its adelic action preserves the norm because it preserves the
Hilbert inner product.

For an invariant closed subspace \(W\), the orthogonal projection \(P\) commutes
with the unitary action. Pulling the form \(\langle (1+P)x,y\rangle\) back along
the dense embedding gives a positive definite form. Its finite and compact
invariance come from the bounded operator comparisons in `adelicCompletion`.
For each real Lie generator, differentiating the smooth scalar coefficients
along the corresponding one-parameter subgroup gives infinitesimal skew
invariance. The computation uses unitarity at positive and negative times,
self-adjointness, and commutation of \(P\) with the action.

Uniqueness of the positive form on the irreducible jointly admissible operator
realization identifies the new form with a positive multiple of the supplied
one. Density implies that \(1+P\) is the same scalar multiple of the identity on
the whole completion. A scalar orthogonal projection has image zero or the
whole space, proving irreducibility for the adelic action on this completion.
