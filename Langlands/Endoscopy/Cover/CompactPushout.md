# Compact changes of kernel and the covering torus

This comparison derives the pushout description at the start of §2.3
of T. Kaletha, *Covers of reductive groups and functoriality*, arXiv
2209.14357v2, pp. 20–21, including the first paragraph of Construction
2.3.1 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The general topological assertion isolates the argument needed when
passing from (2.1.2) to (2.1.1) as well as for the torus.

## Recognition of a pushout

`changeKernel` uses `Langlands.GroupTheory.centralPushoutExtension` on a
central extension $K\to A\to T$ and a continuous homomorphism $p:K\to B$
of compact abelian groups. The new total group is the quotient of $B\times A$
by the subgroup of pairs $(p(k)^{-1},i(k))$. The map `changeKernelMap`
comes from the second factor. `CompactPushoutAt` assumes a topologically
exact input, a locally compact Hausdorff topological group $A$ and a
Hausdorff topological group $B$. It asserts that the output is central
and topologically exact with locally compact Hausdorff total group, and
the map from the old total group is continuous and induces $p$ on kernels.

If another topologically exact central extension of $T$ by $B$ with
Hausdorff total group admits a continuous homomorphism from $A$ over the
identity of $T$ and inducing $p$, then `IsKernelPushout` gives an isomorphism
of topological groups from the pushout preserving both outside terms and
intertwining the given homomorphism with `changeKernelMap`.

## The torus application

`IndexedPushoutAt` identifies `familyExtension` of
`Langlands.Endoscopy.Cover.TorusSplitting` with that pushout for the
pseudo-universal torus extension. For a discrete family $y\mapsto(z_y,c_y)$,
`familyKernelMap` is dual to $y\mapsto z_y$. The continuous homomorphism
`toFamily` retains the torus point and restricts the character by forgetting
the index of a pair. In particular the identity family gives the pushout to
$\bar\pi_1(G)$ in §2.3. The hypotheses on this part are ordinary torus
duality and bounded cochain lifting as in `Langlands.Endoscopy.Cover.Torus`
(Kaletha, Lemma 2.2.1 and Appendix B), with a locally compact Hausdorff
topological group of torus points. `CompactPushoutStatement` joins this
identification with the general recognition theorem.
