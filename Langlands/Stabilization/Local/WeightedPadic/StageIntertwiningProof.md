# Simultaneous comparison on a chamber extension

`stageIntertwining` proves
[StageIntertwiningStatement](StageIntertwining.md). It supplies the
operator hypothesis used in [stage compression](StageCompressionProof.md).

For each outer chamber \(T\), the descent geometry provides an extension
\(U\) with the required radical product. Both base charts and both
extended charts have the prescribed composite inclusions and origins.
The compact groups agree by the base comparison and constancy within
each chamber system.

Use normalized induction in stages for the charts at \(T,U\).
`StageCompression.fixed` restricts the resulting equivalence of sections
to the full fixed spaces at the common level. The restriction \(j\)
evaluates the inner section at the identity on the compact picture.
Its continuity follows from finite dimensionality. On the base spaces
use the given isomorphism \(i\).

Apply [the directed comparison](StageDirection.md) first from the base
to the chosen chambers, then in the reverse direction with the same
identifications. Each direction has its own quotient measure multiplier.
The projection identity of the descent geometry makes the phase at the
extended shift the product of the inner phase and the outer phase at the
projected height. Both blocks remain regular for all sufficiently small
shifts by openness and continuity, including continuity of extension by
orthogonal projection. Substitution of the two standard pairs gives
both identities on this common neighborhood.
