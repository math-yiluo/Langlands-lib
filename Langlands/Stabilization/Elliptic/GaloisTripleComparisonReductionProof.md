# Realization and inner comparison for two Galois triples

`galoisTripleComparisonReduction` proves
`GaloisTripleComparisonReductionStatement`, the comparison of existing
triples used for the second preimage in Kottwitz (1986), Lemma 9.7.
It assumes `DualIsomorphismRealizationStatement`. The inner comparison
`GaloisEllipticTriple.innerRelated_iff_mem_outKernel` is unconditional.

## Realizing a matrix

Write $\mathcal H_A,\mathcal H_B$ for the two embedded extensions and
$L_A,L_B$ for the separate Galois L-groups carrying the dual models.
Suppose $x$ gives an isomorphism of data. Conjugation by $(x,1)$ carries
$\mathcal H_A$ onto $\mathcal H_B$. Let $C$ be the conjugate of $L_A$
by the same element. Taking the fibre over $1$ and applying `dual_eq` to
each triple shows that $C$ and $L_B$ have the same dual group $\widehat H_B$.

The proof of `model_on_conjugate` uses the torus embeddings of `B.model`
unchanged in $C$. Connectedness of the dual, algebraicity, reductivity,
the dual root and centralizer conditions and the comparisons of geometric
tori all transfer by equality of the dual groups. Closedness of $C$ follows
by taking the preimage of $L_A$ under inverse conjugation. Conjugating
the continuous section of $L_A$ gives a continuous section of $C$.

For the lift condition, `lift_in_conjugate` treats a single torus and
a single Galois element $\sigma$. Choose $(d,\sigma)$ in $\mathcal H_B$
by `exists_lift_embed`, so that $d$ induces the required action on that
torus. Then $(x^{-1}dx,\sigma)$ lies in $\mathcal H_A$. By `A.outer`,
its action on $\widehat H_A$ agrees with conjugation by $ak$, where
$(a,\sigma)\in L_A$ and $k\in\widehat H_A$. Thus $(xakx^{-1},\sigma)$
lies in $C$ and acts as $d$ on the target torus. This uses no homomorphic
section of either embedded extension.

The hypothesis now applies to $L_A$ and $C$. The resulting rational
isomorphism realizes $x$ for the original triples because the target
embeddings and the subgroup supplying their inner corrections are unchanged.

## Comparing realizations

Take two realizations with matrices $x,x'$. Their quotient $x'x^{-1}$
is a self-equivalence of the target datum. It normalizes the extension,
and if the two conjugates of the source parameter are $zs_B$ and $z's_B$,
it carries $s_B$ to $z^{-1}z's_B$ by centrality.

Each matrix conjugates the source dual group onto the target dual group.
Rewriting the realization conditions using `dual_eq` gives precisely the
torus hypotheses of `innerRealizationDual` for the original models.
That theorem identifies geometric inner relatedness with the action
of $x'x^{-1}$ on $\widehat H_B$ being inner. Together with the
self-equivalence just proved, this is membership in `B.D.outKernel`.
