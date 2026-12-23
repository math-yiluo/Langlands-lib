# From transverse heights to the auxiliary comparison

Halleck-Dubé, Lemma 16.22, pp. 163–164, computes the contribution of a
transverse place. This module derives the comparison of the removed
blocks from a height calculation on each full chamber system. It
combines the geometric computation of `SegmentFaces` with the coset
calculation in `AuxiliaryTransverse`.

For a root `i` outside the original base Levi, `Auxiliary.Segment`
requires a two-endpoint height description along the projected coroot,
a nonzero mass `m`, and a first moment times direction length `z`. Each
induced block in the top and proper Levi rows satisfies
`InducedDatum.SegmentBlock`. A system containing `i` uses the same
direction in the common Euclidean coordinates and the same scalars.
When `i` is absent, constant heights and mass `m` suffice.

In `InducedDatum.value_of_segmentBlock`, when `i` is present, its
unique preimage under `index` gives the induced coroot. `corootPoint_val`
identifies the projected vectors. By `corootPoint_mem_iff` the induced
vector lies in a relative space precisely when the ambient root belongs
to the node for that Levi. Applying `LeviBlock.value_of_segment` therefore
gives the required ordinary values on every cut. When `i` is absent,
all nodes omit it and `value_of_constant` leaves only the bottom mass.

`Auxiliary.comparisonOfSegment` also applies the membership criterion
on the original interval, then uses `comparisonOfTransverse` to obtain
the endoscopic expansion and nonvanishing. It assumes the measured
height descriptions and their moments. Their realization by orbital
integrals is a separate local calculation.
