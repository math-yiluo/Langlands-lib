# Twisted standard traces at a fixed supercuspidal support

`stableLanglandsTraceSpan_of_support` restricts the triangular standard-trace
argument to a prescribed multiset of supercuspidal support. For each stable
standard module with such a head, the hypothesis places its twisted trace in
the given subspace. Well-founded induction in the multisegment rank order then
places every irreducible twisted trace at that support in the subspace.

The head's cuspidal support is the content of its multisegment by
`isSupercuspidalSupport_of_isLanglandsHead` and support uniqueness. For each
irreducible constituent of the head kernel, `temperedLanglandsHeadOrder` gives a
strictly smaller multisegment, and `Multisegment.RankLE` gives equality of
cuspidal content. The inductive hypothesis thus applies to the kernel
constituents at the prescribed support. The proof concludes by twisted
additivity at the canonical head.

The support restriction refines the standard-trace argument used in
Rogawski, *Trace Paley–Wiener theorem in the twisted case* (1988), Lemma 10.2.
