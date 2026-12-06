# Invariance of the Harris rational orbital sum

The rational orbital sum in Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), §4, weights an
orbital integral by the covolume of the rational centralizer. `GeometricSide.term`
is this product for one representative on the split-centre quotient. Its sum
over the supplied representatives is `GeometricSide.value`.

The theorem `GeometricSide.term_eq_of_isConj` fixes the left-invariant measure
on the ambient quotient group. Conjugate rational representatives have the
same real scale, so they give the same ambient test function. Their images in
the quotient group are conjugate by an element of the discrete rational
subgroup. The theorem `orbitalTerm_eq_of_isConjugate` then identifies their
weighted orbital integrals for the two sets of compatible measures.

If a weighted integral is nonzero, its test is nonzero at some point of the
orbit. For each such term in the first sum, the covering property of the
second list supplies a representative in the same class. Distinctness within
each list and the same covering argument starting in the second list give a
bijection on the nonzero terms. Their equality gives `GeometricSide.value_eq`.
