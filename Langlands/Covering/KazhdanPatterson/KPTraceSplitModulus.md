# The Abel identity in real parabolic normalization

`realSplitModulus` evaluates the archimedean Levi half-modulus of the
singleton block shape at a real diagonal $a$. This specialization connects
the radical measure in parabolic descent to the upper entry measure in
`RealSpinCover.IsAbelPair`.

Put $x_i=|a_i|=\exp(t_i)$. The lower adjoint determinant formula gives
$\prod_{i<j} x_j/x_i$ for its absolute value. Its reciprocal square root is
therefore the half-modulus. Multiplying this by `detFactor t` gives
`rowWeight t`, since

$$\prod_{i<j}x_i x_j = (\prod_i x_i)^{m-1}.$$

The proof of this product identity separates the initial row and uses
induction on the dimension.

`RealSpinCover.IsAbelPair.split_modulus` rewrites both upper entry integrals
as Abel transforms with `realUnipotentVolume`. On the linear side the signs
of the diagonal can be absorbed into an orthogonal left factor. On the cover
side the logarithmic diagonal is $2t$. The determinant correction at $2t$
equals the square of the one at $t$, so cancelling that common positive square
gives equality of the two unipotent integrals weighted by the half-moduli at
$a$ and $a^2$, respectively.
