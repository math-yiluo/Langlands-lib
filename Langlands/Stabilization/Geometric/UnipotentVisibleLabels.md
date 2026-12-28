# Detecting the stable source fibres by transferred tests

In the proper terms of the elliptic expansion in Arthur, *A stable trace
formula I*, §§7 and 10, a stable index may have zero transfer. The
following description retains the original indices, including distinct
ones with the same image.

`AuxiliaryTransfer.Visible` means that the stable distribution evaluates
nontrivially on a transferred test. Under existence of transfer and
compatibility with the two bases, `visible_iff` identifies this with the
existence of an image. Indeed a missing image gives zero on every match.
For an existing image, the corresponding extended basis vector is
nonzero. Transfer a test witnessing this.

For an enlargement and a choice of proper datum or distinguished group,
`labelSet_iff_visible` describes the fibre over the identity as the stable
elliptic indices on the source identity part that are visible. All
distinguished indices pass this test. The proof uses toral images to
recognize the identity part in both directions, automatic admissibility
at the identity, and `OrdinaryProducts.splits_iff` to supply product
factorization. It assumes a quasi-split source, matching for the proper
transfers, ordinary product coverage and independence of the added
ordinary orbital integrals. The spanning hypothesis `SpansOrbital`
uses the transferred integrals `Y.I.stableOrbital ℓ` for every bounded
extended endoscopic label `ℓ` in `Y.I.Stable`. Each added ordinary
orbital integral belongs to their span. There is no restriction to
the stable subset `Y.I.stableClasses`.

`visibleEquiv` gives the bijection by keeping the index and changing
its membership proofs. When the source case belongs to the resolved
system, `visibleMatching` identifies the stable labels at both ends
by reflexivity.
