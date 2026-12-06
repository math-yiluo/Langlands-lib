# Projective vector and covector actions on polynomials

The two lists of variables describe a column normalized to have last
coordinate \(1\) and a covector normalized to have last coordinate
\(-1\). The raw variations are \(-Xv\) and \(wX\). The coefficient
removed along each homogeneous vector is its raw last-coordinate
variation divided by its fixed last coordinate. The column tangent
is therefore \(-Xv-(-Xv)_{\mathrm{last}}v\), and the covector
tangent is \(wX+(wX)_{\mathrm{last}}w\).

Lean stores the covector as \(S w^{\mathsf T}\), where
\(S=\operatorname{diag}(1,\ldots,1,-1)\). Both stored columns have
last coordinate \(1\), so `normalizingCocycle` reads the last
coordinate variation in these stored coordinates. This is
\((-Xv)_{\mathrm{last}}\) for the column and \(-(wX)_{\mathrm{last}}\)
for the covector. `projectiveDerivation` is the derivation specified
by their tangent actions.
The proof of the Lie identity differentiates the matrix-vector
products and uses the cocycle identity to account for the variation
of the normalization. `projectiveLie` adds multiplication by the
linear combination of the cocycles with the two scalar parameters.

For an off-diagonal matrix direction joining the final coordinate to
one of the affine coordinates, `projectiveLie_raisingMatrix` identifies
the action with the negative of the corresponding `raising` operator.
`exists_projectiveLie_generators` therefore obtains finite generation
from the bounded monomials.

`aeval_projectiveLie_of_preserves_lines` evaluates the action at a
point whose column and covector lines are preserved by the given
matrix. The tangent part vanishes at that point. The remaining scalar
is the covector eigenvalue times its parameter minus the column
eigenvalue times its parameter.

On matrices supported in the positive block, the two normalization
terms vanish. `projectiveLie_compactBlock_apply` gives the derivation
of the linear changes of the column and covector coordinates there.
