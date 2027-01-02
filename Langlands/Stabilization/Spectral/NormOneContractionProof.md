# Contraction after removing the split centre

`Langlands.Stabilization.Spectral.normOneContraction` proves
[`NormOneContractionStatement`](NormOneContraction.md). Let $G$ be a connected
reductive group over a number field $F$ with affine total space and affine,
locally finite type structure morphism smooth of relative dimension $d$.
Fix any closed matrix embedding $\rho:G\to\mathrm{GL}_N$. Write $V$ for the
real tangent space `smoothModel F d` at the identity of $G(F_\infty)$ and
$B$ for the [weighted trace pairing](WeightedFrame.md) for $\rho$. Let
$p$ denote `normOneInf` and $Z$ its differential at the identity. A direction is norm-one
if the logarithmic differentials of all rational characters vanish on it.

## The projection and the pairing

The canonical adelic product decomposition shows that $p$ fixes norm-one
points and sends points in the positive split centre to the identity. For
any $k\in G(F_\infty)$ we have $k=a\,p(k)$ with $a$ central. Hence
$p(kxk^{-1})=p(k)p(x)p(k)^{-1}=kp(x)k^{-1}$. Differentiating this equality
at $x=1$ using `normOneInf_smooth` gives
$Z\operatorname{Ad}(k)=\operatorname{Ad}(k)Z$.

For any norm-one direction $Y$, `normOneTangentFlow` gives a smooth curve $c$
through the identity with velocity $Y$ and with all values norm-one. Applying
the chain rule to $p\circ c=c$ gives $ZY=Y$. Every $ZX$ is norm-one by
`normOneTangent_direction`, so $Z^2=Z$.

By `splitCentreTangentDecomposition` write $X=Y+T$ with $Y$ norm-one and
$T$ the velocity of a smooth curve through the identity whose adelic
inclusion lies in the canonical positive split centre. The projection is
constant along that curve, so $ZT=0$ and $ZX=Y$. The equality
`canonicalSubgroup_eq_imageSubgroup` gives the image condition for the
canonical split torus in [`splitTrace`](SplitTraceProof.md). Its
orthogonality clause gives $B(T,W)=0$ for every norm-one $W$.

The tangent kernel addition law, linearity of the matrix differential and
traces, and distributivity of matrix multiplication give additivity in the
first argument. Hence $B(ZX,W)=B(X,W)$ for norm-one $W$. By symmetry of
the matrix trace pairing, for arbitrary $X,Y$ this yields
$$
 B(ZX,Y)=B(ZX,ZY)=B(X,ZY).
$$

## Removing one projection in the sum

The lemma `contract_projection` takes any finite family $(X_i)_{i\in\mathrm{Fin}(n)}$
with signs $s_i=-1$ on $J$ and $s_i=1$ elsewhere, such that $ZX_i=X_i$ on
$J$ and $\sum_i s_i B(Y,X_i) X_i=Y$ for every $Y$. The first condition holds
here because the directions indexed by $J$ are norm-one.

Let $D:V\to\mathbb R$ and $E:V\to\mathbb C$ be real-linear, and view real
scalars in $\mathbb C$ in the following sums. Expand $ZX_i$ in the $D$
factor, interchange the finite sums, and use $B(ZX_i,X_j)=B(ZX_j,X_i)$.
This gives
$$
 \sum_i s_i D(ZX_i) E(ZX_i)
 =\sum_j s_j D(X_j)\sum_i s_i B(ZX_j,X_i) E(ZX_i)
 =\sum_j s_j D(X_j) E(ZX_j).
$$
Indeed the inner sum applies $E\circ Z$ to the expansion of $ZX_j$ and
$Z^2=Z$. In the difference of the two outer sums each summand indexed by
$J$ vanishes individually. Dropping the signs therefore gives
$$
 \sum_i D(ZX_i)E(ZX_i)=\sum_i D(X_i)E(ZX_i).
$$
