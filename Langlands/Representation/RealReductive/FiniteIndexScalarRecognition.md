# Recognizing a finite-index model from two embedded actions

Let $H\le V$ be normal subgroups of $G$. The condition
`HasNoIntertwinersOutside V ρ` on an action of $H$ says that for $g\notin V$
every bounded operator intertwining $\rho$ with its conjugate by $g$ is
zero. This condition passes to an irreducible action $\pi$ of $V$ when
both occur isometrically in the same irreducible unitary representation
$\delta$ of $G$ and the smaller action is nonzero.

`exists_nonzero_translated_composite` uses the intersection of the
kernels of all translates of a nonzero bounded operator. The intersection
is closed, invariant and proper, hence zero under irreducibility. Thus a
suitable translate composes nontrivially with any nonzero input map.

For embeddings $i$ of $\pi$ and $j$ of $\rho$, choose $x$ so that
$A=i^*\delta(x)j$ is nonzero. Then $A\rho(h)=\pi(xhx^{-1})A$.
If $T$ intertwines $\pi$ with its conjugate by $g\notin V$ and is nonzero,
then $TA$ is nonzero, since otherwise $T\pi(v)A=0$ for every $v\in V$.
Another use of the composite lemma gives $A^*\pi(v)TA\ne0$ for some
$v\in V$. This intertwines $\rho$ with its conjugate by $x^{-1}vgx$,
which is outside $V$ by normality. The contradiction proves
`HasNoIntertwinersOutside.of_occurrence` and
`HilbertRepresentation.noIntertwinersOutside_of_embeddings`.

For `HilbertRepresentation.exists_scalarModel_of_embeddings`, assume
$V$ has finite index and is covered by the image of a homomorphism $f$
and its right translate by $c\in V$. The embedded irreducible action
along $f$ extends to $V$ if $c$ acts by the prescribed scalar on the
embedded space. Restriction of $\delta$ there gives an irreducible
unitary action of $V$. By the preceding argument it has no outside
intertwiners. The commutant criterion
`isTopologicallyIrreducible_finiteIndexInducedAction` and the Frobenius
sum in `exists_equiv_finiteIndexInducedAction_of_embedding` then give
an isometric induced model for $\delta$.
