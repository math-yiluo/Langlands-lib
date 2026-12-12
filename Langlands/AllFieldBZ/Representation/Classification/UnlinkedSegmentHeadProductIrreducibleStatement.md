# Unlinked products of special representations

`Langlands.AllFieldBZ.Classification.UnlinkedSegmentHeadProductIrreducibleStatement`
states the sufficient direction of Kudla's Theorem 1.2.5(d) in universe zero.
For a nonarchimedean local field packaged as `F` with topological data `T`,
let `d` be an ordered family of segments and smooth complex representations
of their respective degrees, of positive total rank `n`. Suppose each
representation is a head of its segment, and every pair of segments is
unlinked. Then `d.induced` is irreducible.

For a segment starting at a supercuspidal class represented by `A` and of
length `m`, `IsSegmentHead` uses the unique irreducible quotient of the
increasing product of twists by the powers `0,…,m−1` of the normalized
absolute determinant. This is Kudla's `Q(Δ)` in Theorem 1.2.2(i).
`Segment.IsLinked` requires that the union of the two supports be a segment
support and neither contain the other (Definition 1.2.4). Thus repetitions
are allowed, and the ordering hypothesis of Theorem 1.2.5 holds because
precedence entails linkage. The given order is used in the normalized
upper parabolic induction with right translation. The proposition makes no
claim about linked products or existence of the individual heads.

The source is S. S. Kudla, *The local Langlands correspondence: the
non-archimedean case* (1994), equations (1.1.3)–(1.1.4) and §1.2,
pp. 368–371, especially Theorem 1.2.5(d), p. 371.
The retained volume `Jannsen-Kleiman-Serre--Motives Part II (proceedings)--1994.pdf`
has source ID `kudla-1994-local-langlands-nonarchimedean` and SHA-256
`0e1f9bc9986fc136081f0eed1aaafb50302acacb5a23e9538581f2f5b533198b`.
