# Eigenvalues of the geometric multiplication torus

Let $F$ have characteristic zero and let $E=F[\omega]$ with $\omega^2=d$
for a nonsquare $d$. Fix an embedding $\tau:E\to K$ in a separable closure.
The homomorphism `geometricEigenvalue` on the $K$-points of the norm-one
torus includes the point in the Weil restriction and evaluates `splitWeilPoint`
at $\tau$.

Write $u=\tau(\omega)$. If $x$ has quadratic coordinates $(a,b)$ via
`affineTorusEquiv`, its eigenvalue is $a+bu$. The theorem
`eigenbasis_diagonalizes_geometric` identifies the matrix of `schemeEmbed`
in the ordered basis `eigenbasis` with the diagonal matrix of that eigenvalue
and its inverse. This applies to all geometric points and uses no choice of a
rational lift of $x$.

## Derivation

The calculation extends `eigenbasis_diagonalizes` from rational points using
`schemePointsEquiv_expand`. First, `affineTensor_expand` transports the
expansion of the tensor through the isomorphism from the sections of the
affine test scheme to its ring. The result is $1\otimes a+\omega\otimes b$.
Evaluating on pure tensors gives `geometricEigenvalue_eq`. Applying the same
equality to $x^{-1}$ and using `torus_inv_val` gives $a-bu$ as the inverse
eigenvalue. Finally `affinePointsEquiv_schemeEmbed` identifies the ambient
matrix with the multiplication matrix. Multiplication of the two columns of
`eigenbasis` now proves the formula entry by entry, using $u^2=d$ and $u\ne0$.
