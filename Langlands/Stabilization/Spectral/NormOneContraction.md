# Norm-one projection in a frame contraction

Let $G$ be a connected reductive group over a number field $F$, with
affine, locally finite type structure morphism smooth of relative dimension
$d$ and a closed matrix embedding $\rho$. In the real tangent model at the
identity of $G(F_\infty)$ write $Z$ for `normOneTangent` and $B$ for
`weightedTangentPairing` attached to $\rho$.

`NormOneContractionStatement` asserts that $Z$ fixes every vector killed by
the differentials of all rational character logarithms, commutes with
$\operatorname{Ad}(k)$ for every $k\in G(F_\infty)$ and satisfies
$B(ZY,W)=B(Y,ZW)$ for every pair of vectors.

Suppose $X_i$ is a finite family and $\epsilon_i$ is $-1$ on a subset $J$
and $1$ elsewhere. Assume
$$
\sum_i \epsilon_i B(Y,X_i) X_i=Y
$$
for all $Y$, with $X_j$ in the common kernel above for $j\in J$.
For every real-linear functional $D$ with real values and every real-linear
functional $E$ with complex values, the further assertion is
$$
\sum_i D(ZX_i)E(ZX_i)=\sum_i D(X_i)E(ZX_i).
$$

This identity is used to contract derivatives along projected frame
directions. It comes from orthogonality of the split central and norm-one
directions for the real trace pairing. Self-adjointness transfers one
projection to the second factor in the signed sum, where applying the
projection twice gives the same result. The terms for $J$ already agree
individually, giving the displayed unsigned formula.
