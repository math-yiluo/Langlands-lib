# Adjoint translates of a transversal slice

Let $F$ be a nonarchimedean local field and $G$ a smooth affine group
scheme over $F$, locally of finite type, with Lie algebra
$\mathfrak g(F)$ (`RationalLie.Space G`) in its module topology. Let
$V\subseteq\mathfrak g(F)$ be a linear subspace containing $y$ with
$$V+\operatorname{im}(\operatorname{ad}y)=\mathfrak g(F).$$
`RationalLie.AdjointSliceStatement` says that for every neighbourhood
$M$ of $y$, the set
$$\{\operatorname{Ad}(g)v \mid g\in G(F),\ v\in V\cap M\}$$
is a neighbourhood of $y$. Only $\mathfrak g(F)$ carries a topology in
the statement. The set ranges over all rational points $g$, so no
topology on $G(F)$ is involved.

This file states the theorem and does not prove it.

## Origin and intended proof

This is the standard submersion argument for slices. Over a complete
valued field it rests on the inverse function theorem for analytic maps
(Serre, *Lie Algebras and Lie Groups*, Part II, Chapter III). Consider
the morphism of smooth $F$-schemes
$$\mu\colon G\times V\to\mathfrak g,\qquad (g,v)\mapsto\operatorname{Ad}(g)v.$$
Its differential at $(1,y)$ is $(X,w)\mapsto[X,y]+w$. By the hypothesis
this differential is surjective, so $\mu$ is smooth at $(1,y)$. The
smooth locus is open. On rational points, a smooth morphism is open for
the topologies coming from $F$ (the $F$-analytic implicit function
theorem). Applying this to the neighbourhood $G(F)\times(V\cap M)$ of
$(1,y)$, restricted to the smooth locus, gives the claim.

The private lemma `constantCoefficientPoint_mem_open_sliceImage` in
`Langlands.GroupScheme.Lie.OpenTorusLieSlice` makes the same argument
for a torus slice, using `mem_smoothLocus_of_isTangentSurjectiveAt` and
`isOpenMap_smoothSchemePointMap`. The statement here needs the analogous
argument for an arbitrary linear slice, with the slice parameter
localized near $y$.

The statement is one of the three inputs to the proof route described
in `RegularToralOrbitClosed`. There $V$ is the Engel subalgebra of a
point $y$ in the closure of a regular toral orbit.
