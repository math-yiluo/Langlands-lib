# Restricting a torus comparison after the Weyl change

`diagramRestrictedTransport` proves
[`DiagramRestrictedTransportStatement`](DiagramRestrictedTransport.md).
It connects the Weyl change in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.2, pp. 149–150, with the torus comparison for the
smaller Levi in §5.4, pp. 153–154, (3)–(4). In this statement the field
`T.inner` of the [restricted shift](DiagramShiftRestriction.md) relates
the cocharacter maps by `T.w.val.coweightEquiv` itself. The companion
[`diagramForwardRestrictedTransport`](DiagramForwardRestrictedTransportProof.md)
handles the forward convention, which uses `coweightEquiv.symm`. The
two proofs differ only in which normalizer representative is chosen.

Write \(d\) for the torus isomorphism and \(u\in N\) for the correction
given by the hypothesis `IsDiagramTorusTransport g n i f D.inner N y`, and
\(w\) for the Weyl element `T.w` of the larger group \(n\).

**A normalizer representative.** For the pinned maximal torus of \(n\),
`GroupScheme.weylGroup` identifies the image of the normalizer on
characters with the image of the Weyl group. For any Weyl element \(x\),
choose a \(K\)-point \(z\) of \(n\) whose normalizing torus automorphism
\(\sigma\) acts on characters by `x.val.weightEquiv`. Invariance of the
lattice pairing under \(\sigma\) and perfectness of the pairing identify
the action of \(\sigma\) on cocharacters with `x.val.coweightEquiv.symm`,
the inverse transpose (the private lemma `representative_symm`). Applied
to \(x=w^{-1}\), Mathlib's `RootPairing.Equiv.coweightEquiv_inv` turns this
into `w.val.coweightEquiv` (the private lemma `representative`). So
\(\sigma\) acts on cocharacters exactly as the coweight map of \(w\).

**The new chart.** `IsSplitTorus.exists_hom_of_cocharacterMap` realizes
`T.small.inner` and its inverse by morphisms of split tori. Their
composites agree with the identities on every cocharacter, so
`IsSplitTorus.hom_ext_of_cocharacters_over_field` makes them mutually
inverse; this gives the torus isomorphism \(c\) required in the
conclusion.

**The comparison after inclusion.** Followed by the inclusion of the
torus of \(s\) and the base change of `T.face.incl`, the chart \(c\)
equals \(d\) followed by the inclusion of the torus of \(n\) and
conjugation by \(z\). By the normalizing property the right side is
\(d\), then \(\sigma\), then the inclusion. On a cocharacter \(l\) the
left side is `T.small.inner l` followed by the inclusions, which
`T.face.torus` rewrites as `T.face.push (T.small.inner l)` followed by the
inclusion into \(n\). By `T.inner` this cocharacter is
`w.val.coweightEquiv (D.inner l)`, which is the image of
`D.inner l` \(= l\circ d\) under \(\sigma\). So the two maps agree on every
cocharacter. The target group may be noncommutative, but the equalizer
of the two maps on \(K\)-points is a submonoid. It contains all
cocharacter values, hence every \(K\)-point of the split torus, which is
a product of such values. The field \(K\) is algebraically closed, hence
infinite, and the target is affine, so the two maps agree as morphisms of
group schemes.

**The correction in \(N\).** The image hypothesis writes the image of
\(z\) under \(f\) as \(f(z)=yvy^{-1}\) with \(v\in N\). Composing with
the base change of \(f\), naturality of conjugation moves conjugation by
\(z\) to conjugation by \(f(z)\). The original comparison then gives
\(i\) followed by conjugation by \(yu\) and then by \(f(z)\), that is,
by conjugation by \(f(z)\,yu=y(vu)\). Since \(vu\in N\), this is the required
comparison for `T.face.incl ≫ f` and `T.small.inner` with the same
\(i\), \(N\) and \(y\).
