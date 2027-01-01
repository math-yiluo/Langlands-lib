# Transport of graded spectra and cocharacter scales

`WeylLift.pullSpectrum` moves a spectrum from the target of a lift to its
source. Each source direction indexes the block of its normalized image.
The split equivalence carries the axis of this block back to the source.
Negation commutes with the map of directions, so both duality laws hold.
`pullSpectrum_trace` proves preservation of `TraceAxes`. The scalar in a
trace duality is multiplied by the normalization factor of the target ray.
This factor cannot vanish because the image is a root direction.

For a lift with representative one, `SplitMatrices.along` and `Spans.along`
transport a realization by integral diagonal cocharacters and its real
spanning property. Conjugation fixes the matrices, and the split equivalence
carries the span onto the new split part.

For a pinned classical path with full split center, `PinnedPath.coroot_at`
identifies a scaled axis of the transported standard spectrum with the
integral cocharacter of a signed absolute line. The scale is the field factor
times the degree at the original level. The proof applies `rayAt_inverse`
from `ArchimedeanAbsoluteRay`, then transports `coroot_axis` from the base
label. `degree_neg` records that opposite weights have equal level degrees.
