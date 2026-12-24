# Images of diagonalized dual tori are maximal matrix tori

The module connects diagonalized embeddings of complex dual tori ([`Algebraicity`](Algebraicity.md)) with the matrix tori of `StandardModel.IsMatrixTorus` and `StandardModel.IsMaximalMatrixTorus` (module `Langlands.Stabilization.StandardModel.MatrixTorusConjugacy`). It then deduces from the conjugacy of maximal matrix tori, `StandardModel.MatrixMaximalTorusConjugacyStatement`, that matrix conjugations between such tori come from lattice isomorphisms.

## Main results

- `isMatrixTorus_range`: let $X$ be a lattice with a $\mathbb Z$-basis $b_1,\dots,b_r$, and let $j$ be a diagonalized embedding of $\operatorname{Hom}(X,\mathbb C^\times)$ with weights $w_i$. Then the image of $j$ is a matrix torus. Writing $w_i=\sum_k a_{ik}b_k$, a character $z$ is determined by $t_k=z(b_k)$ (`char_apply_eq_prod`, `charOfBasis`), and the diagonal entries are $\prod_k t_k^{a_{ik}}$.
- `IsMatrixTorus.mul_comm`: elements of a matrix torus commute.
- `isMaximalMatrixTorus_of_centralizer`: a matrix torus $S\le G$ with $G\cap Z(S)=S$ is a maximal matrix torus of $G$. A matrix torus $U$ with $S\le U\le G$ is commutative, so it lies in $G\cap Z(S)=S$.
- `conjEmbed_diag`, `conjEmbed_centralizer`: conjugating an embedding $j$ by $x$ gives the embedding `conjEmbed x j` $=x\,j(\cdot)\,x^{-1}$. It is diagonalized by $p x^{-1}$. If $g\in G\iff xgx^{-1}\in G'$, then the centralizer property $G\cap Z(\operatorname{im}j)=\operatorname{im}j$ passes to $G'$ and `conjEmbed x j`.
- `exists_latticeEquiv_of_conj_groups`: assume `MatrixMaximalTorusConjugacyStatement`. Let $G'$ be algebraic and connected, let $x$ satisfy $g\in G\iff xgx^{-1}\in G'$, and let $j$, $j'$ be injective diagonalized embeddings of the dual tori of lattices with finite bases, with the centralizer property in $G$ and $G'$. Then there are $y\in G'$ and $\ell:X\simeq X'$ with
$$y\,\bigl(x\,j(z'\circ\ell)\,x^{-1}\bigr)\,y^{-1}=j'(z')\qquad\text{for all }z'.$$
The images of `conjEmbed x j` and $j'$ are maximal matrix tori of $G'$. The conjugacy statement gives $y\in G'$ conjugating the first onto the second. `exists_latticeEquiv_of_conj` applied to the matrix $yx$ then gives $\ell$.

These hypotheses hold for the dual torus embeddings of a dual model: diagonalizability and the centralizer property are clauses of `Langlands.Stabilization.Elliptic.IsDualEmbedding` (module `Langlands.Stabilization.Elliptic.DualModel`), with $G$ the dual group `MatrixLGroup.dual`.
