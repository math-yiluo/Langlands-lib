# Extending a matrix on orthonormal columns

`Wall.Heisenberg.Corner m n` consists of an $n$ by $m$ complex matrix $C$ with $C^*C=1$. This is an internal construction for inserting the three-dimensional unitary rank-one model into a larger ambient group.

The linear map `push` sends $X$ to $CXC^*$. Cancellation of $C^*C$ gives multiplicativity, hence preservation of all positive powers. The map `extend` sends $A$ to $1+C(A-1)C^*$, acting on the columns by $A$ and as the identity on their orthogonal complement. Expanding the product shows that this is unital and multiplicative. Both maps preserve adjoints. The continuous homomorphism `hom` on general linear groups extends the matrix and its inverse by this formula.

If $J$ and $B$ are Hermitian with $JC=CB$, its adjoint identity gives $C^*J=BC^*$. Expanding the form difference for the extended matrix then gives the push of $A^*BA-B$, which vanishes for an isometry of $B$. Ordinary unitarity also follows directly from multiplicativity and adjoints.

For `extend_exp`, remove the constant term from both exponential series. Applying the continuous linear map `push` to the remaining series for $X$ gives the remaining series for `push X` term by term. Uniqueness of the sum and restoration of the identity yield the formula.
