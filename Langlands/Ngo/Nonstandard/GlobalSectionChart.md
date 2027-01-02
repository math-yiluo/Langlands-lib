# Linear coordinates on the space of sections

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6 uses the
linearity of restriction to a truncated disc in imposing the local conditions
on a global parameter. Section 8.8.7 applies the same argument to the
nonstandard comparison. Here we construct the global coordinates for that
linearity argument. A scheme isomorphism with affine space alone would allow
nonlinear changes of coordinates.

Suppose the section functor of $C$ over $X/k$ is represented by $A$ and
`L : LinearStructure C E` describes sections by a tuple of sections of
quasicoherent coefficient modules $E_i$. Assume $X$ is proper over $k$.
Choose finite bases of $H^0(X,E_i)$ and a bijection from their disjoint
union to an index type $\alpha$. The morphism `chart` from affine space on
$\alpha$ to $A$ classifies the linear combinations of the basis sections
with the coordinate functions as coefficients. Naturality of these
coefficients gives `chart_apply` on every test scheme. On affine test schemes
`SectionCoordinates.combination_bijective` gives bijectivity component by
component. The affine test for isomorphisms yields `chart_isIso` and hence
the new `representation` of the section functor.

Use the basis index of a finite dimensional $k$-space $V$ as $\alpha$.
For each extension field $F/k$, `representedSections_apply` identifies the
components of the section for $v\in F\otimes_k V$ with the corresponding
linear combinations, using the coordinates of $v$ in the extended basis.
Distributivity and compatibility of scalars with the map into global functions
prove `linearSections`. For a finite family satisfying `HasFiniteAffineSections`,
`exists_linear` uses finiteness of global sections and chooses $V=k^\beta$
where $\beta$ is the disjoint union of the basis indices. A dimension count
provides the required bijection once over $k$, so the same representation
works for every $F$ in the given universe. Surjectivity of restriction to jets
is a separate interpolation question.
