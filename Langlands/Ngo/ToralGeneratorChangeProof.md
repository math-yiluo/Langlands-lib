# Weighted changes of generators and their Jacobians

The proof of `ToralGeneratorChangeStatement` uses only the algebra isomorphisms
and homogeneity in `ToralGenerators`. In lattice coordinates, substitution of
the first system of generators commutes with projection from a weighted degree
to the corresponding ordinary degree. For a monomial this follows by multiplying
homogeneous powers of the generators, and it extends by additivity. The image
of each polynomial expressing a generator of the second system is homogeneous
of the prescribed degree. Since substitution is injective, projection to this
weighted degree fixes that polynomial.

For a substitution of polynomials the partial derivative chain rule follows by
induction using additivity and the product rule for multiplication by a variable.
With gradients arranged as rows, the resulting matrix is the product of the
substituted Jacobian matrix and the matrix of the substitution. Taking determinants
and composing a polynomial automorphism with its inverse gives a product equal
to one. Thus its Jacobian is a unit, hence a nonzero constant over the field.
The determinant computation also works for the empty set of variables.
