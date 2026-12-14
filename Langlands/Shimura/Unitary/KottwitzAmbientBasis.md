# Determinant of the ambient tangent comparison

This module derives the rational change of basis used in the comparison of associated measures for Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285.

`linearTangent` packages the ambient conjugation on the algebra coordinate and the scalar embedding on the multiplier coordinate as a linear map over the base field. In `exists_basis_change`, expand its values on the reference basis in the supplied target tangent basis. Write $Q$ for the resulting matrix over the base field and $M$ for the matrix of the transported target basis in the geometric reference basis. Semilinearity of geometric transport and `AmbientConjugator.forward` identify the columns of $M Q$ with those of the identity after embedding $Q$ in the geometric field. This uses linear independence of the geometric reference basis.

Since $M$ has determinant one, injectivity of the base embedding gives $\det Q=1$. The inverse matrix therefore has determinant one and changes the reference basis into vectors mapping to the target basis.
