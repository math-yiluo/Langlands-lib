# A determinant change of variables for rectangular matrices

Let \(K\) be a second-countable locally compact topological field with a continuous multiplicative modulus \(\chi\) giving additive Haar scaling. Write \(d(A)=\chi(\det A)\) on \(GL_b(K)\). Given a measure \(\mu\) on square matrices, pull back its restriction to invertible matrices to \(GL_b(K)\) and multiply by the density \(d(A)^{-b}\).

`rectangularDeterminantChangeOfVariables` applies the map \((A,X)\mapsto(A,AX)\) to the product of that group measure and additive Haar measure on \(M_{b,a}(K)\), weighted by \(d(A)^{b+a}\). The image is the product of \(\mu\) restricted to invertible matrices and the same rectangular additive Haar measure. To prove the identity, apply Tonelli to nonnegative measurable functions, use `haarMeasure_map_rectangular` on each fiber to obtain \(d(A)^{-a}\), and cancel the two densities with the positive determinant power.

This is the measure substitution used when rewriting a compactly supported integral of a function of \([A,AX]\) as a determinant distribution on the square block \(A\). It accounts for the shift by the sum of the two block sizes in the additive determinant exponent. The identity follows from the additive matrix change of variables and the determinant density on the general linear group.
