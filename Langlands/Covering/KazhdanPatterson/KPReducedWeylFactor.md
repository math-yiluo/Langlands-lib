# The reduced Weyl factor

For $g\in\mathrm{GL}_n(F)$, let $P_g$ be the characteristic polynomial of
$\operatorname{Ad}(g)-1$ on the matrix algebra. Define `kpReducedDiscriminant`
as its lowest nonzero coefficient. This extends the construction in
`BaseChange.weylDiscriminant` to allow the multiplicity at zero to vary.
For a nonarchimedean local field `kpReducedWeylFactor` is the square root of
the residue-normalized absolute value of this coefficient. It is positive
everywhere by monicity of $P_g$.

The proofs of conjugation invariance and compatibility with field embeddings
apply the matrix calculations of `BaseChange.WeylDiscriminantEigenvalues`
to the full polynomial. Conjugation acts by a change of basis, and embedding
the field applies the same embedding to all the matrix entries and preserves
the support of the polynomial.

For an upper triangular representative with diagonal $d_i$, the product
formula `kpReducedDiscriminant_triangular` is

$$\prod_{(i,j)\,\colon\, d_i\ne d_j}(1-d_i/d_j).$$

Indeed `BaseChange.WeylDiscriminantRegularity` computes the shifted adjoint
characteristic polynomial in an ordered matrix basis. Taking lowest nonzero
coefficients is multiplicative. A pair of equal entries contributes the factor
$X$ to the polynomial and hence one to the coefficient. All other pairs
contribute the constant term of the corresponding factor. The formula
applies after extension to an algebraic closure and triangularization.

On the regular semisimple locus `kpReducedWeylFactor_regular` identifies this
factor with `kpWeylDiscriminantFactor`. In the triangular calculation the
pairs with $i=j$ already give $X^n$. The coefficient of degree $n$ is nonzero
by the ordinary Weyl differential formula, so the remaining product has
nonzero constant term and the two coefficients agree.
