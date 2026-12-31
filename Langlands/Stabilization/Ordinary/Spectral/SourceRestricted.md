# Height cuts inside a prescribed spectral support

In the proof of Corollary 5.2 in Arthur, *A stable trace formula III.
Proof of the main theorems*, §5, pp. 71–73, one can restrict the new
auxiliary factor to the unramified component. This module derives local
pieces for `MinimalProducts` on a space with any set `s` of allowed labels.
The same construction accommodates a singleton and the unrestricted set.

`sourcePart` takes the inverse image of a height window under the inclusion
of `sourceSupported` on `s`. For labels contained in `s`, `sourcePartEquiv`
forgets the redundant support condition. `sourceParabolic` collects these
subspaces at individual free heights for individual labels in `s ∩ P`.
`sourcePartRow` is an ordinary orbital integral on the restricted space.

`SourceTori.supportCut` restricts the free height projection. The twist law
keeps each cut in the allowed support. The cut belongs to the corresponding
part, and summing the cuts over any finite superset of the heights in a
test's support recovers that test. `supportCut_row` shows that an orbital
integral in a given fibre is unchanged by the cut at its height.

`ComponentCover.restrict` moves a cover to a subspace containing the space
being covered. In the proof the image of the proposed sum under inclusion
contains the original intersection and each relevant component separately.
`SourceTori.partCover` uses this argument for a partition on any subset of
`s`. It assumes the window on `s` outside `P` is contained in the target
at this height. Under `SourceStableSpectrum` the joint kernel of the sums
of `sourcePartRow` is the part on `s ∩ t`, by restriction of the result
on all compact tests. `partNullCover` then uses the same hypothesis on the
remainder. The geometric density and Paley–Wiener conditions in these
results are explicit inputs.
