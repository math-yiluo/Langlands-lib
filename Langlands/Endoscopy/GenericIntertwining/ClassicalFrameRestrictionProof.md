# Identifying the prescribed product under field restriction

`classicalFrameRestriction` proves `ClassicalFrameRestrictionStatement` for use with p-adic groups in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The real and complex operator identities are separate.

`ClassicalFrame.compositeTower` gives the scalar tower for the composite algebra map. In any such tower, `ClassicalFrame.restrict` precomposes each cocharacter with $B^\times\to F^\times$. The composite map into $K$ gives the required matrix and the image of $-1$ is $-1$, so centrality in the full Levi survives. Faithfulness identifies any chosen witnesses by comparing matrices in `ClassicalFrame.eval_eq`.

`ClassicalFrame.correction` takes the pinned representatives $g,f,j$ and the cocharacter $c$ from the path property. Their matrices identify them with the representatives of the three given lifts. The two product identities are
$$
fg=j c(-1),\qquad j=fgz,
$$
where $z$ is the element in the given `LiftProduct`. Cancelling $j$ yields $z^{-1}=c(-1)$. Evaluation agrees over the smaller field, and the square identity for $c(-1)$ gives $z^2=1$. These identities and the defect formula from the path property constitute the correction with the original product.
