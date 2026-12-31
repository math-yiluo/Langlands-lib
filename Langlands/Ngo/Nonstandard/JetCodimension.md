# Codimension and geometric points of a prescribed jet fibre

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6, fixing the truncated coefficients of a section cuts out an affine space of codimension equal to the number of coefficients. This module proves the codimension calculation for the affine parametrization in `LinearJetFiber` and transfers it to `CameralJetCoordinates`.

## The generic point

For a surjection $V\to W$ of vector spaces over $k$ with $V$ finite dimensional, choose an origin in the prescribed fibre and use a basis of the kernel for free coordinates. `translated` evaluates a linear form after subtracting the origin. `aeval_translated` computes the pullback of this polynomial to the fibre by expanding the basis vectors in the ambient basis. A linear retraction onto the kernel therefore extends its coordinate functions to affine linear polynomials, proving `coordinate_surjective`.

`generic` is the prime ideal given by the kernel of polynomial substitution for the parametrization. By surjectivity the quotient is the polynomial ring of free coordinates. The dimension formula for prime ideals in finite type domains over a field and rank-nullity give `coheight_generic`, namely that the coheight of this point in the ambient scheme is $\dim_k W$. For `n` distinct discs with trivialization index `ι` and length `N`, `coheight_fiber` gives $n\cdot |\iota\times\mathrm{Fin}(N)|$ under the surjectivity hypothesis.

## Two kinds of geometric points

`generic_vector` evaluates the free variables in an algebraic closure of the fraction field of their polynomial ring. The injection of this ring into the field ensures that the image in the ambient scheme is exactly `generic`. This vector satisfies the prescribed equation.

For an open containing `generic`, `exists_parameter` chooses a basic neighbourhood contained in the open. Its defining polynomial pulls back to a nonzero polynomial on the fibre. It stays nonzero over the algebraic closure of the ground field and therefore has a nonvanishing value there by polynomial function extensionality. This proves `meets_of_generic`. Under the coordinate compatibility hypothesis, `hasSection_of_generic` sends that vector to a geometric section and verifies the jet tuple with `prescribed_iff`. Containment of the generic point in the open is a separate geometric condition.
