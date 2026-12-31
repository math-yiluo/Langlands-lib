# Fixed finite double-coset tests for inducing labels

For every admissible irreducible reference class $d$ on a group identified topologically with $\mathrm{GL}_n(k)$ over a nonarchimedean local field, there is a compact open subgroup $K$ and a finite set $X$ of group elements such that **for every** admissible irreducible class $d'$ on this group,

$$d'=d\quad\Longleftrightarrow\quad
\forall x\in X,\quad \Theta_{d'}(1_{KxK}/\mu(K))=\Theta_d(1_{KxK}/\mu(K)).$$

Here $\Theta$ denotes a distribution character with the given Haar measure. The quantifier order distinguishes this from the [two joint samples](ProperHeadCorner.md) where the points depend on both classes. There is no bound of two on $|X|$ in this assertion.

## Construction

`LocalGroup.LabelTests.of_matrix` uses the [principal-level construction](ProperHeadLevel.md) for $d$ and `of_generators`. The latter takes the finite collection of [bounded products](ProperHeadWords.md) in the corner generators. Normalized double-coset elements span the corner. By `Submodule.subset_span_finite_of_subset_span`, finitely many suffice to span a subspace containing all those products. Choosing group representatives gives $X$. `test_apply` identifies the resulting Schwartz–Bruhat functions, including the factor $1/\mu(K)$.

In `matches_iff`, agreement of the distribution characters puts the chosen corner elements in the kernel of the difference of the level traces. The entire span is then in that kernel, so the bounded product criterion gives equality of classes. The converse is immediate by substitution.

## Application to inducing labels

This is a derived test for [coherence in fixed coordinates](ProperHeadLabels.md) in the setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.5, 1.6 and 1.10. Assume supercuspidal determinant compatibility and fix the Weil rows, point groups and topological matrix identifications. `GeneralLinear.headTests` makes the choices above block by block using the pulled-back Langlands heads. For any assignment of inducing classes, `HeadTests.matches_iff` identifies simultaneous agreement with equality to the reference assignment. `coherent_iff` identifies agreement with coherence, and `unique` proves unique existence of a passing assignment. The finite lists are specified by existence and choice, one per block.
