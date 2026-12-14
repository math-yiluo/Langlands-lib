# The ordinary Jacquet module of a special constituent

`rankTwoLinearFactors` bundles the two inducing character lines as smooth representations of $\mathrm{GL}_1$ for a pair of characters with open kernels over a nonarchimedean local field of characteristic zero.

When the first character is the second multiplied by the absolute value, `rankTwo_special_jacquet` identifies the normalized Jacquet module of any irreducible socle of the decreasing principal series with the external tensor product of these lines in the given order.

The proof uses the length-two segment beginning with the lower character. The special constituent theorem supplies a head of the increasing induction that embeds into the decreasing induction. The strong socle property identifies this head with the supplied representation. The quotient case of `segmentFullJacquetFormula` gives the reversed segment factors, and evaluating their determinant powers at exponents one and zero gives the stated lines. This is an internal specialization of the segment formulas to rank two.
