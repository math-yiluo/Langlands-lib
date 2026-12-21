# Archimedean test functions

In group coordinates on a twisted space, `ArchTest.source I G` uses the
smooth compactly supported complex functions `manifoldTestFunctions I G`.
A base point identifies the left torsor with the group. Both real and
complex groups are viewed as real Lie groups. For a central extension,
use the projection $p$ in compatible coordinates, the inclusion $i$ of
the central torus and its character $\chi$. The space
`ArchTest.auxiliary I p i χ` consists of smooth functions satisfying
$$
 f(i(c)x)=\chi(c)^{-1} f(x),\qquad
 \operatorname{supp}(f)\subset p^{-1}(K)
$$
for some compact $K$ downstairs. Here support is topological support.
This construction makes sense for any such maps. Centrality, the
identification of the kernel, smooth structures on rational points and
the character attached to the endoscopic data belong to the application.

## Topology

`Space.stage K` fixes the support bound. The topology of this stage is
induced by all maps to $C(L,\mathbb C)$ taking the restriction of a word
of left translation derivatives to a compact $L$ upstairs. These spaces
of continuous functions use the sup norm. The derivative in a direction
$X$ uses the differential of $y\mapsto f(y^{-1}x)$ at $1$, as in
[the left regular action](../../Representation/Archimedean/ManifoldTestEnvelopingAction.md).
The empty word gives the test itself. By `word_support`, derivatives
remain supported inside the original support. For ordinary tests with
support in $K$, taking $L=K$ therefore controls the derivative everywhere
(`source_norm_le`). Thus the stage seminorms give uniform convergence on
the whole group for each word. Words suffice for the usual enveloping
algebra seminorms since elements of the complex enveloping algebra are
finite linear combinations of products of real directions. For auxiliary
tests the compact sets $L$ implement local uniform convergence along the
central fibers, allowing nonunitary characters.

`Space.topology` is the finest locally convex complex vector topology
making the stage inclusions continuous. To prove `Space.continuous_iff`,
pull the topology of a locally convex target back along the linear map.
This gives a locally convex vector topology, coarser than the final
space topology exactly when the stage restrictions are continuous. The
infimum defining `Space.topology` then gives continuity. Applying this to
`derivatives` proves continuity of the full family. The empty word on
singletons separates points, so the inductive limit is Hausdorff.

The definitions follow C. Mœglin and J.-L. Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1 (2016),
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
I.2.4 p. 34 and I.5.2 pp. 120–121, with the adaptation to central
extensions of I.5.6 pp. 131–133. The topology here is on tests before
passage to invariant or stable quotients.
