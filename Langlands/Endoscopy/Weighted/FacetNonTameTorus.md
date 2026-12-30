# Pulling directions back through a split adjoint action

Let $k$ be a finite field of characteristic $p$. Assume `WaldspurgerGood N p` and $\operatorname{rank}_{\mathbb Z} D.X\le N$. Write $T$ for the adjoint action of a geometric point $g$ in a split chart, expressed in the toral and root coordinates of `Residues`. At a rational position $v$, give the toral block shift zero and a root block $a$ shift $v(a)$. Assume `PreservesCosets`, meaning that each toral vector and each root basis vector maps into blocks whose shifts differ from its shift by a rational with denominator prime to $p$.

`edge` relates a root input $a$ to each active output of $T e_a$. It relates the toral input to **all** outputs of tame shift. This convention includes the toral pair even in dimension zero. A nonzero output of $T Z$ has a related nonzero input (`edge_source`). Indeed, decompose $Z$ as its toral part plus a sum of multiples of root basis vectors and evaluate a nonzero output coordinate. At least one summand contributes. Injectivity gives an output for each root input (`edge_row`), and surjectivity and `edge_source` supply an input for each root output.

## Pullback by torus conjugation

Take a rational toral direction $w$ vanishing on the roots of tame shift. For each homomorphism $\chi\colon\mathbb Q\to\bar k^\times$, realize $\chi\circ w$ by a torus point $t$. Its adjoint action, expressed by `diagonal`, fixes the image under $T$ of the entire toral subspace by the coset hypothesis. Hence $g^{-1}tg$ fixes the original toral subspace pointwise.

`torus_of_fixed` obtains a regular vector there. Each root functional on that space is nonzero, since its coroot gives $2$, which is nonzero under the good characteristic and rank bounds when the root exists. The infinite residue closure allows simultaneous avoidance of these kernels. The root discriminant at the vector is a unit. The Weyl order is also a unit by `weyl_isUnit_of_good_bar`. Thus `GeometricLie.mem_range_of_toralVector_fixed` puts the conjugate in the torus, including for the full group of points under consideration.

Let $l$ denote the character evaluations of this conjugate. The intertwining identity in `conjugate` compares the two diagonal actions. On $T e_a$, `character_on_edge` gives

$$l(a)=\chi(w_b)$$

on every edge from a root $a$ to a block $b$, where $w_b$ is zero for the toral block. The equality follows by canceling a nonzero coordinate of that block. Choose one such $b$ for each $a$, and put $q(a)=w_b$.

The homomorphisms $\chi$ separate rationals (`separate`). If two rationals differ, send their difference to a nonidentity unit on the cyclic subgroup it generates, then extend by divisibility of $\bar k^\times$. Consequently $q$ is independent of the choice of output. It respects opposite roots and root sums because each $\chi\circ q$ does. The lemma `extend_assignment` uses `exists_addMonoidHom_root_eq` to extend $q$ through the split root datum to a rational linear form on the character lattice. The resulting direction vanishes on tame roots because every output for such an input has tame shift. It satisfies the required equalities also on the enlarged toral row. This proves `Wild.compatible`.
