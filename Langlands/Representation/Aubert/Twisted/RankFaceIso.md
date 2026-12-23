# Invertibility of the signed comparison at fixed rank

`rationalFiniteRank` selects finite-length representations of the ambient
rational group whose irreducible subquotients have cuspidal rank $t$.
For $t\le |K|$, `rationalRankFaceIso` compares the rank functor after
opposite Jacquet restriction with standard restriction after the ambient
rank functor, in Levi coordinates. Its forward map is `rationalRankFaceMap`.
The hypotheses are the rational Aubert exactness statement and equality of
lengths of `aubertFaceSource` and `aubertFaceTarget` on irreducibles.

The calculation keeps the signed map of the cut complexes for the
comparison of component actions in the setting of AGIKMS, Appendix B.
It derives invertibility from `General.RationalAubertFaceIso`.
On a support of the specified rank, the forward map of
`rationalAubertFaceIso` is the composite with isomorphisms changing models
on the source and target. Cancelling them proves invertibility on that
support. For every other rank the inclusion of the corresponding block is
zero by `rationalAubertSupport_hom_zero`.

`SmoothRep.isIso_of_selected_blocks` applies to additive functors out of a
category of smooth representations. When an inclusion vanishes the block
has zero identity, so even the zero map serves as an inverse on its images.
The block isomorphisms now assemble, and naturality on the jointly
epimorphic family of inclusions identifies the resulting forward map with
the original transformation. Applying this to the rank face map and using
its naturality gives the stated natural isomorphism.
