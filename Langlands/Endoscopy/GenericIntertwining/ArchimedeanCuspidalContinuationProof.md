# Holomorphic continuation of the cuspidal Jacquet integral

`cuspidalJacquetContinuation` proves the continuation assertion of Wallach, *Real Reductive Groups II*, Theorem 15.4.1, in the right covariant section convention of `CuspidalJacquetContinuation`.

First, `derivedJacquetConvergence` supplies a single threshold $t$ for absolute convergence. The same translated positive cone works for every `SmoothWhittaker` functional whose restriction to smooth vectors belongs to the span of the iterated Lie derivatives of the inducing functional $\omega$. Moving derivatives onto the vector on the split component of the zero Levi, then allowing compact conjugates of the resulting differential operator, leaves the growth exponent of $\omega$ unchanged. Only the restriction of $\omega$ to smooth vectors needs to be continuous.

The threshold and its convergence proof give precisely the input `DerivedJacquetCone` for `derivedJacquetContinuation`. The empty word of derivatives includes $\omega$ itself. The continuation theorem uses weighted Jacquet integrals to generate moments and produces one family $\Omega$ satisfying `EntireJacquet`. On a translated positive cone, its values on smooth sections equal the absolutely convergent Jacquet integrals. On every complex affine parameter line, its values on any flat family of sections are entire.

Both steps use genericity of the cell, unitarity of the inducing representation and the `SmoothWhittaker` hypothesis. The proof therefore needs neither the separate convergence hypothesis nor the cuspidality and irreducible discrete series hypotheses in the statement.
