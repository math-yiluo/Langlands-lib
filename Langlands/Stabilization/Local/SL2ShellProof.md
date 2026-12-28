# Computing the regular split shell

`SL2Check.shell` proves `ShellStatement`. The set of integral matrices is
the product of four compact open balls. Pulling it back along the closed
embedding of the determinant-one group gives compactness and openness of
$K$. Thus the characteristic function of $K$ is locally constant with
compact support and defines a Schwartz–Bruhat test. The ultrametric
inequality proves closure under multiplication and
the rank-two inverse formula proves closure under inversion. Cancellation
then gives the two invariances of the characteristic function.

For $|x|\leq1$ take the identity lower factor. For $|x|>1$ multiply

$$
\begin{pmatrix}x&0\\1&x^{-1}\end{pmatrix}
\begin{pmatrix}x^{-1}&1\\-1&0\end{pmatrix}=n(x).
$$

The second matrix is integral. The gap $3/2$ has norm $1/3$ and direct
multiplication gives $y$ as the upper right entry in `slice y`. The
diagonal entries are units, so integrality is exactly $|y|\leq1$.
For integral $y$ the kernel of reduction is the ideal $(3)$, where
$|y|\leq1/3$. Elsewhere $|y|=1$. These two cases give the claimed
values of the logarithmic length.

On the integral ball the spherical factor is one, so `weighted` is the
integral of the length alone. This length is zero on $(3)$ and one on
the other two residue classes. It is continuous and hence integrable.
Its translates by zero, one and two sum pointwise to two by the three
cases in the residue field. Integrating and using translation invariance
and the normalization $\mathrm{vol}(\mathbb Z_3)=1$ gives
$3\,\mathrm{weighted}=2$, hence $\mathrm{weighted}=2/3$.
