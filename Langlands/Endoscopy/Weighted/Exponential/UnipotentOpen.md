# Openness of topological unipotence

`ToralDensity.isOpen_topUnipotent` concerns an affine group of finite type over a complete nontrivially normed field $F$. For a natural number $p$ with $\|p\|_F<1$, the set of rational points $g$ with $g^{p^n}\to 1$ is open. The proof is an elementary contraction argument for use in the local exponential theorem.

First work in a normed ring $A$ with $\|p\|_A<1$. Choose $q$ strictly between $\|p\|_A$ and $1$. The continuous geometric sum $f(x)=\sum_{i<p} x^i$ equals $p$ at one, so $\|f(x)\|<q$ on some ball about one. Since

$$x^p-1=f(x)(x-1),$$

raising to the power $p$ preserves this ball and reduces the distance to one by a factor of at most $q$. Induction bounds $d(x^{p^n},1)$ by $q^n d(x,1)$ there. For each $x$ with $x^{p^n}\to 1$, some power $x^{p^k}$ lies in the interior of the convergence locus. Continuity of the power map gives the same conclusion nearby. Convergence of the tail starting at $k$ implies convergence of the original sequence.

For matrices the proof uses the operator norm induced by the maximum norm on vectors. For positive size, the scalar inclusion is isometric. Size zero is immediate. The theorem `affineLinearEmbeddingStatement` supplies a closed linear embedding of the group. By `MatrixRepresentation.isClosedEmbedding_rationalMatrix` and `Units.isOpenEmbedding_val`, the composite on rational points into matrices is a topological embedding. It reflects the power limit, so the required set is the inverse image of the open matrix locus.
