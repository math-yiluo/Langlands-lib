# Centralizing the connected fixed subgroup of a pinned automorphism

`Langlands.Endoscopy.Principal.pinnedFixedCentralizer` proves
[`PinnedFixedCentralizerStatement`](PinnedFixedCentralizer.md). Let \(T\) be
the pinned split maximal torus of \(G\), let \(i:C\to G\) represent the
fixed subgroup of the pinned automorphism \(\theta\), and write
\(j:C^\circ\to G\) for the composite with the identity component inclusion.
The equality on complex points is
\[
Z_{G(\mathbb C)}\bigl(j(C^\circ(\mathbb C))\bigr)=Z(G(\mathbb C)).
\]

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma E.5.1, p. 200 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
use a maximal torus of the connected fixed group and the restrictions of
absolute roots. The Lean proof uses a single invariant regular cocharacter
and a single invariant tangent vector. It requires no bound on the order
of \(\theta\).

## From complex points to the pinned torus

Take \(g\) in the left side and let \(\sigma\) be conjugation by \(g\).
The maps \(\sigma\circ j\) and \(j\) agree on complex points. Smoothness
of \(C^\circ\) gives reducedness and local finite type, and affineness of
\(G\) gives separatedness. Thus `fixes_map` applies `hom_ext_rationalPoints`
over the algebraically closed field \(\mathbb C\) to obtain equality as
morphisms.

In `regular_fixed` take \(\nu=\sum_{\alpha>0}\alpha^\vee\) in the actual
cocharacter lattice of \(T\). Its pairing with each root is twice the
root's height, hence nonzero by
`BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero`. To see
invariance, `exists_rootDatumEquiv_of_torusCompatibleIso` gives the
contravariant root datum equivalence induced by \(\theta\). Its coweight
map is postcomposition by \(\theta|_T\). Injectivity of the coroot indexing
and the pinning's coroot equation identify its inverse index permutation
with the pinning permutation. It therefore preserves the simple support.
`BasedBorelExponent.positiveCorootSum_coweightMap` gives invariance of
\(\nu\), and the torus inclusion square gives invariance of its composite
\(\chi:\mathbb G_m\to G\).

In `fixes_torus`, representability lifts \(\chi\) to \(C\). Connectedness
of \(\mathbb G_m\) gives a factorization through \(C^\circ\) by
`IdentityComponent.factor`. Thus \(\sigma\) fixes \(\chi\). The split
maximal torus is maximal split, so `genericCentralizer` identifies the
dynamic centralizer of \(\chi\) with the centralizer of \(T\).
`torusCentralizer_gm_eq_dynamicCentralizer` and
`mem_torusCentralizer_base_iff` translate this into pointwise fixedness
of the torus inclusion under \(\sigma\).

## Recovering the simple-root vectors

Let \(X=\sum_{a\in\Delta} X_a\) be the sum of the chosen simple-root
vectors. `fixes_sum` reindexes by the pinning permutation to get
\(d\theta(X)=X\). In `fixes_tangent`, this equality says that the
corresponding dual-number point belongs to the fixed subgroup functor.
Here the representation on all tests is essential.
`SubgroupFunctor.IsRepresentedBy.lie_eq_range_identityComponent` places
\(X\) in the image of \(dj\). Differentiating \(\sigma\circ j=j\)
therefore gives \(d\sigma(X)=X\).

As \(\sigma\) fixes the torus inclusion, `lieKernelHomLinear_mem_weightSpace`
puts \(d\sigma(X_a)\) in the same weight space as \(X_a\). In `fixes_vectors`,
`isInternal_weightSpace_of_isSplitTorus` gives independence of the weight
spaces, which restricts to the simple roots by injectivity. Comparing the
sums gives \(d\sigma(X_a)=X_a\) for every simple root. The theorem
`pinnedAutomorphismRigidity` now gives \(\sigma=1\). Evaluating on all
complex points shows that \(g\) is central. The reverse inclusion is
`Subgroup.center_le_centralizer`.
