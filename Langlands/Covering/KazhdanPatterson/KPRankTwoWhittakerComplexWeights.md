# The complex weights along the rank-two root line

These identities compare the local factor in the finite Whittaker expression of
Kazhdan and Patterson, *Metaplectic forms*, §II.3, with the complex principal
series used in the continuation. On the trace-zero line the shift in the two
exponents is $(z/2,-z/2)$. The angular characters and the half modulus stay
fixed. Combining the two positive bases by the real logarithm gives
$|d_0/d_1|_{\mathbf C}^{z/2}$, where $|x|_{\mathbf C}=\|x\|^2$. The full
principal-series weight is entire in the shift and never vanishes.

For a lifted complex diagonal the isometry of the completion with the complex
numbers identifies this absolute value with `kpRankTwoLocalRootAbs`. The
splitting takes the diagonal into the local inducing torus. Its adelic image
belongs to the power center, where the star character restricts to the given
character. The zero shift of `kpComplexPlaceDiagonalTwistedWeight` therefore
identifies the unshifted weight. Multiplication by a central element contributes
its genuine character value. This proves `kpRankTwoWhittakerLocalWeight_inr_mul_rootAbs`
for the whole line.
