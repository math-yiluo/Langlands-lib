# A common interpolation grid for complex slices

For a function $f$ on the adelic cover of a totally imaginary field write
$q(g)$ for its argument's complex coordinates, $J$ for the split lift and
$B(g)=gJ(q(g))^{-1}$. The function `kpReplaceComplexFactors` is
$$
 R(y,F)(g) = f(B(g)J(y))\prod_v F_v(q(g)_v).
$$
Under the local section identities, `kpReplaceComplexFactors_factorization`
proves directly that its finite factor is $b\mapsto f(bJ(y))$ by using
multiplicativity of $B$ and the identity $q(J(x))=x$.

`KPComplexSphericalInterpolation` asks for a finite set of tuples $y$ and
compact-finite flat families $F_{y,v}$ of type $k_v$ such that $f$ is the sum
of $R(y,(F_{y,v}(s_v))_v)$ over that set. `kpComplexSphericalInterpolation`
proves this for positive rank under the local section identities, compact
finiteness at infinity and membership of every lifted one-place left slice
in the principal series of parameters $(k_v,s_v)$.

The proof uses the same finite-dimensional duality as the interpolation of
selected places. Fix $v$ and restrict attention to base points $g$ with
$q(g)_v=1$. The slice $x\mapsto f(J_v(x)g)$ is compact-finite by
`kpArchimedeanSliceCompactFinite`. Decompose $x$ into a diagonal, an upper
unipotent and a unitary matrix $\kappa(x)$. Principal series covariance and
commutation of $g$ with $J_v$ express the slice as the inducing weight times
an evaluation at $g$ of the right translate of $f$ by $J_v(\kappa(x))$.
These translates lie in the finite-dimensional compact orbit span. Thus all
such slices lie in the image of its dual by the same weighted evaluation map.
Intersect this image with the compact-finite principal series to obtain $W_v$.

Choose interpolation sets and functions for the $W_v$ once. For every $g$,
all partial functions of $x\mapsto f(B(g)J(x))$ lie in the corresponding
$W_v$ by the single-place lift identity and commutation with $B(g)$. Apply
`grid_interpolation` at $q(g)$ and extend each interpolation function to a
flat family via `kpComplexProfileFlatFamily` and `transferProfile_self`.
