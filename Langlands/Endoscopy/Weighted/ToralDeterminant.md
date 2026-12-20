# The Lie discriminant in split coordinates

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.2, p. 1785, takes the determinant of the adjoint
endomorphism modulo the Lie centralizer. The absolute discriminant in
Halleck-Dubé, §16, p. 150, refers to the ambient group, even for a point
in a proper Levi. `ToralPoint.rootProduct` is the product of the values
of the toral point on **all** roots of the based datum. It is nonzero for
a regular point, including the empty product for a torus.

The formula `GeometricLie.discriminant_coordinates` identifies the
determinant itself with this product over a splitting field, for a toral
tangent with the indicated ambient coordinates. This is the step before
taking an absolute value and a square root.

For an endomorphism factored as $i q$ with $q$ surjective and $i$
injective, the first isomorphism theorem identifies the quotient operator
with $q i$. Factoring through the image and extending scalars shows
that the determinant modulo the kernel commutes with scalar extension.
`discriminant_extend` applies this to the Lie kernel using compatibility
of the bracket with coefficient maps. `discriminant_adjoint` proves
invariance by adjoint conjugation over the extension.

For a split pinning, the torus weight decomposition is internal.
Differentiating the torus action gives the bracket on each weight space.
The zero weight contributes nothing to the image, and each root space
is a line with nonzero eigenvalue by regularity. The proof of
`detModuloKernel_of_lines` chooses one vector on each line, proves that
these vectors form a basis of the image and computes its diagonal
determinant. Finally the ambient root bijection reindexes the product.
