# Geometric Frobenius on the loop groups of a closed place

Let $K/k$ have degree $n+1$ over the finite field $k$, and fix an embedding of $K$ into the algebraic closure $\Omega$ over $k$. For an affine group scheme $G$ over $K[[t]]$, `positiveCycle` and `loopCycle` give product coordinates for the positive and punctured loops with coefficients $K\otimes_k\Omega$. In either case the factors have coefficients $\Omega$, with the same $K$-structure. Membership in the image of the positive loops is tested on all the factors.

These maps apply the finite product formula for loops to the cyclic splitting of the coefficient tensor. In particular, coordinate $i$ of `loopCycle` is the loop map induced by $x\otimes y\mapsto xy^{|k|^i}$. For any group functor, `rotate_projection` applies functoriality to the coefficient identities for successive branches and for the return from the last branch. It follows for both loop groups that changing coefficients by $1\otimes\sigma_k$ for geometric Frobenius $\sigma_k$ acts by
$$
 (b_0,\ldots,b_n)\longmapsto (F(b_n),b_0,\ldots,b_{n-1}),
$$
where $F$ is induced by geometric Frobenius relative to $K$.

Assume Lang surjectivity for $F$ on the positive loops over $\Omega$. A solution of $b^{-1}F(b)=a$ gives a solution $c=b^{-1}$ of $aF(c)=c$. Apply the cyclic Lang lemma with the whole positive loop group as subgroup, then invert the product isomorphism. This gives the same solvability for the tensor coefficient action. Naturality of restriction to the puncture carries each solution to a solution in the integral image. The argument requires neither injectivity of restriction nor commutativity of $G$.
