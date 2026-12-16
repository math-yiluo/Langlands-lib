# Intertwining a constant-weight affine character

`kpAffineIntertwining` proves `KPAffineIntertwiningStatement`. Let $F$ be
a nonarchimedean local field, $\varpi$ a uniformizer, $I^+$ the Iwahori
radical in $\mathrm{GL}_{m+1}(F)$, and $R$ the cyclic rotation with lower
left entry $\varpi$. Let $f$ be the affine test defined by a nontrivial
additive character $\psi$ of the residue field and a constant nonzero
weight $t$. Say $g$ intertwines the character if $f(a)=f(b)$ whenever
$a,b\in I^+$ and $ag=gb$, as in `KPIntertwines`. Every such $g$ satisfies
$$
g=zR^k u\qquad(z\in F^\times,\ k\in\mathbb N,\ u\in I^+).
$$

## Proof

`kpAffineOrderReduction` gives a matrix $y=R^{-j}z_0g$ lying in the
Iwahori order with at least one nonzero diagonal residue. It still
intertwines the character by centrality of scalars and invariance of the
character under conjugation by $R$.

For a cyclic index $i$ let $Y$ be an elementary matrix in the radical of
the order supported on the edge from $i$ to its successor. Its affine
coordinate there can be any residue $x$ by `exists_resOf_eq` and
`coord_single`. Both $a=1+yY$ and $b=1+Yy$ belong to $I^+$ and $ay=yb$.
Writing $d_i$ for the diagonal residues of $y$, the two product formulas
`coord_order_mul` and `coord_mul_order` turn the intertwining identity into
$$
\psi(t d_i x)=\psi(t x d_{i+1}).
$$
If $d_i\ne d_{i+1}$, the differences of the two arguments run through the
entire residue field, contradicting nontriviality. All diagonal residues
thus agree. Dividing $y$ by a diagonal entry with nonzero residue gives
an element of $I^+$, which yields the claimed factorization.

This internal argument uses the radical as a two-sided ideal to test
intertwining directly. It supplies the group calculation for bounding
multiplicities in irreducible representations.
