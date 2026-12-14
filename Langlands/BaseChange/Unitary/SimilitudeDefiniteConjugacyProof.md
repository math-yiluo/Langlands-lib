# From algebra conjugacy to definite similitude conjugacy

In the definite matrix chart, the diagonal entry of $g g^*$ is a sum of squares. Since the multiplier is invertible and the size is positive, the multiplier is positive. Split both similitudes into positive scalars and unitary factors by `positiveScalarUnitaryProduct_surjective`. Their multipliers are the squares of the positive scalars, so the scalar factors coincide.

The algebra conjugacy then cancels the common central scalar. The unitary factors have equal characteristic polynomials by `Matrix.charpoly_mul_comm` applied to the conjugating product. The definite spectral theorem `isConj_definiteUnitary_of_charpoly_eq` gives a unitary conjugator. Its image under the inclusion into the similitude group still conjugates after multiplication by the common scalar.

For each projection of the coefficient algebra to the real numbers, apply the induced coefficient homomorphism to the multiplier and the algebra conjugacy. The involution-preserving matrix equivalence carries these data to the matrix case just proved. Finally `split_conjugacy` uses a basis to identify the similitudes with affine points. Functoriality and the equivalence of affine points over a product with tuples of points identify all projection maps. A tuple of the resulting real conjugators therefore gives a conjugator over the original coefficient algebra.
