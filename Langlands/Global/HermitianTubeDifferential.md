# Measuring size by an injective transverse differential

The norm estimate in `IsTubeChart` can be obtained from a vector-valued
observation $q$ on the ambient space. Given a linear map $J$ from the
transverse parameter space to the observation space, `tubeObservation`
applies `LinearMap.leftInverse` of $J$ to $q$ and takes the norm. The
comparison lemmas assume injectivity of $J$ so that this left inverse
recovers the original parameter on the image.

`IsTubeChart.of_linear` treats a chart $g(z,p)$ with the required center and
neighborhood properties. Suppose $q(g(z,p))=L(p)f(z)$ where $f(0)=0$,
$f$ has derivative $D$ there, and the linear maps $L(p)$ depend continuously
on $p$ at each input. Assume $L(p_0)D=J$. Write $T(p)=J^{\rm left}L(p)$.
In finite dimensions pointwise continuity gives operator norm continuity.
Near $p_0$ the operators $T(p)$ are bounded and $T(p)D$ tends to the identity.
The proof bounds the error by the sum of
$\|T(p)(f(z)-Dz)\|$ and $\|(T(p)D-1)z\|$. Differentiability and operator
norm continuity bound each by half the desired multiple of $\|z\|$.

`IsTubeChart.of_columns` specializes this argument to observations obtained
by applying a matrix depending linearly on $f(z)$ to a continuous family
of columns. At $p_0$ the columns are the standard basis, so the derivative
condition uses just the matrix evaluated at $Dz$.
