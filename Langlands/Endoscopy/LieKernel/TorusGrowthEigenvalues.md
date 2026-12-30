# Height and the logarithms of eigenvalues

`TorusGrowth.log_coordinates` is a linear algebra estimate for the regular
torus integral bound. It applies to a group homomorphism $A:T\to GL_d(K)$
over an ultrametric normed field with a fixed common eigenbasis $(b_i)$.
Write $A(t)b_i=d_i(t)b_i$. Put $\ell_i(t)=\log\|d_i(t)\|$ and let
$H$ denote the logarithm of `HarishChandraSchwartz.glNorm`, which uses
entries of both a matrix and its inverse.

Invertibility implies that every $d_i(t)$ is nonzero. Applying the matrices
to $b_i$ gives $d_i(t)=d_i(s^{-1}t)d_i(s)$. Hence
$\ell_i(t)-\ell_i(s)=\ell_i(s^{-1}t)$. For any $B\in GL_d(K)$ the vector
$B b_i$ is a nonzero eigenvector for $B A(s^{-1}t)B^{-1}$. In a coordinate
of maximum norm the ultrametric triangle inequality bounds the norm of the
eigenvalue by the maximum entry norm. This proves

$$
\ell_i(t)-\ell_i(s)\le H(B A(s^{-1}t)B^{-1}).
$$

Conversely, suppose every coordinate difference has absolute value at most
one. The eigenvalues of $A(s^{-1}t)$ and of $A(t^{-1}s)$ all have norm
at most $\exp(1)$. If $U$ takes vectors to their coordinates in the fixed
basis, the column identities give $A(s^{-1}t)=U^{-1}D U$ for the diagonal
matrix $D$ of the eigenvalues. Apply `entryNorm_mul_le` twice, then repeat
with $s,t$ exchanged. The resulting height bound is
$\log(\operatorname{glNorm}(U)\exp(1)\operatorname{glNorm}(U))$.
Only this last estimate depends on the choice of basis.
