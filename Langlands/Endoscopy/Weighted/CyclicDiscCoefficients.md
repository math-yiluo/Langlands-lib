# Frobenius on the residue tensor of a closed place

Take a finite extension $K/k$ of finite fields with $[K:k]=n+1$. Fix a compatible embedding of $K$ into an algebraically closed algebraic extension $\Omega$ of $k$. Let $q=|k|$ and write $\sigma_k$ and $\sigma_K$ for geometric Frobenius over the indicated fields.

`CyclicDisc.split` is the $K$-algebra isomorphism
$$
 K\otimes_k\Omega \longrightarrow \prod_{i=0}^{n}\Omega,
 \qquad x\otimes y\longmapsto (x y^{q^i})_i .
$$
The $K$-algebra structure on every factor comes from the fixed embedding. This form of the splitting allows the same group over $K$ to be used on every branch.

To prove bijectivity, `embeddings` first lists the embeddings of $K$ in $\Omega$ by precomposing the fixed embedding with the first $n+1$ powers of geometric Frobenius on $K$. They are distinct by its order and exhaustive by the cardinality formula for the embeddings of a separable extension. The proof applies the separable tensor decomposition after commuting the tensor factors, reindexes by this list, and applies the $i$-th power of arithmetic Frobenius in coordinate $i$. This cancels the geometric power on $x$ and gives the stated formula. Evaluation on $x\otimes 1$ proves $K$-linearity.

Let $e_i$ be the projections `branch` and $s=1\otimes\sigma_k$. The two change-of-coefficients identities are
$$
 e_{i+1}s=e_i\quad(0\le i<n),\qquad e_0s=\sigma_K e_n.
$$
The proof checks them on $1\otimes y$. The first uses $(\sigma_k y)^q=y$, and the second also uses $|K|=q^{n+1}$. In particular degree one gives precisely the return action. These identities derive the cyclic convention for geometric disc coefficients from finite field arithmetic.
