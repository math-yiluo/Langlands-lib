# Matrix algebra conjugation over a product of fields

`Langlands.MatrixAlgebra.exists_unit_conj_of_algEquiv_pi` proves that an
algebra automorphism of a full finite matrix algebra over a product of
fields is inner. It applies to a dependent product of fields.

At a product index, multiplication by the scalar idempotent supported at
that index isolates its component. The given automorphism respects this
scalar action, so it and its inverse descend to algebra homomorphisms of
the field's matrix algebra. They give a field-linear algebra equivalence.
`exists_unit_conj_of_algEquiv` supplies an invertible conjugating matrix
in each field, and the coordinatewise matrices and inverses assemble to
one unit over the product. This is the componentwise consequence of
Skolem–Noether for matrix algebras.
