# Connected rational realizations

The underlying realization uses the rational chart and the actual topological group isomorphism. The maximal parabolic data identify both literal scheme images and conjugated standard subgroups, including a contracting cocharacter of the full split component with prescribed scalar image.

## The two groups and the chart

Let $F$ be a nonarchimedean local field. A `RationalRealization F G` has a `LocalGroup.RationalChart` and a topological group isomorphism $e:X\to G$, where $X=\mathbf G(F)$ has the point topology. The chart supplies the connected reductive group scheme, a maximal split torus and a generic cocharacter. Thus one may work with a concrete group, including an identity subgroup with its induced topology, without a definitional identification with $X$. The data provide no extension of the connected theory to a larger disconnected group.

`rep` and `classMap` are pullback along $e$ on smooth complex representations and on the finite-length Grothendieck group. `op` uses the canonical rational alternating operator, with the dynamic finite-length results. In the universe of representation spaces `max (u+1) v`, `InSeries I π` uses the actual standard parabolic and its Levi intersections in the definition of cuspidal support for $e^*\pi$. `IsAubertDual π σ` requires such an $I$, finite length of both actions and
$$
D_X(e^*[\pi])=(-1)^{|I|}e^*[\sigma].
$$
Here $D_X$ sums normalized induction after normalized Jacquet restriction with coefficient $(-1)^{|J|}$ for each subset $J$ of the simple roots. This fixes a sign convention for a class identity. The definition entails no assertion of existence of a dual.

## A specified parabolic

For a `ClassicalLevi` of $P$ with $M\simeq\mathrm{GL}_k(E)\times H$, take a field $E$ with an $F$-algebra structure and topology. The construction works for $E=F$ or a quadratic extension and does not use the degree. `RationalData` requires a rational parabolic, Levi and geometric unipotent radical, with an isomorphism given by multiplication. The three point images map exactly onto $P,M,U$ under $e$. The full split component $A$ of the rational Levi has a cocharacter $c$ whose value at $t\in F^\times$ maps to $((t\,1_k),1)$ via $F\to E$. Its dynamic unipotent subgroup is the specified radical. This fixes the contracting orientation while retaining all split central directions in $A$.

A coatom $J$ of the simple-root subsets and $x\in X$ identify the standard triple with the same concrete triple via $y\mapsto e(xyx^{-1})$. `pointEquiv` and `standardEquiv` are the induced topological isomorphisms to $M$. `ClassicalParabolics.RationalRealization` gives these choices for each maximal proper member of the supplied parabolic system. Constructing the chart, identifying the parabolic system and verifying these hypotheses for individual classical groups are separate mathematical problems.

These are internal comparison data for the normalized functors in AGIKMS, arXiv:2410.13504v3, Appendix C.1, pp. 165–167, and their use in Lemma 7.2.3, p. 125. The scheme conditions come from `RepresentedParabolic`, `ParabolicRootPresentation` and the rational standard families of `Aubert.General`. They make explicit the coordinates implicit in the classical notation.
