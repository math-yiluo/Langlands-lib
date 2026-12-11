# Uniqueness from regular restriction on a real reductive Lie algebra

Let \(L\) be a finite-dimensional real Lie algebra with central radical and let
\(B\) be a nondegenerate symmetric invariant bilinear form. On any open domain
in \(L\), an adjoint-invariant distribution annihilated by \(p(\Box_B)\) for
a nonzero complex polynomial \(p\) vanishes if it annihilates all tests
supported on the regular locus. Here \(\Box_B\) is the quadratic action
defined using the inverse of \(B\). The declaration
`realAdjointDistribution_eq_zero_of_vanishingOn_regular` permits any finite
basis in the definition of this action.

The proof uses strong induction on the dimension of \(L\) with the form,
open domain, distribution and polynomial varying. When the derived ideal
is zero, every adjoint endomorphism is zero, so every point is regular.
Otherwise consider a support point in the domain with nonnilpotent adjoint
action. Its Jordan semisimple part has a proper reductive centralizer.
The invertible transverse slice gives a weighted distribution on an open set
in this centralizer with the same polynomial annihilator for the restricted
form.

Regularity transfers through the slice chart. A slice test supported on
regular parameters, multiplied by the transverse weight and a normalized
orbit test, gives a product test whose support maps into the ambient
regular locus. Thus the weighted slice factor vanishes on the regular
locus of the centralizer. Induction makes the factor zero, and multiplication
by the smooth reciprocal weight makes the unweighted factor zero. The
chart factorization then gives ambient vanishing on a neighborhood of the
chosen point.

The remaining support in the domain is adjoint-nilpotent.
`realNilpotentDistribution_eq_zero_of_invariantQuadraticPolynomial` removes
it. This combines the centralizer descent and nilpotent elimination used in
Wallach, *Real Reductive Groups I*, §§8.3.12 and 8.3.14, into a uniqueness
argument for distributions with vanishing regular restriction.
