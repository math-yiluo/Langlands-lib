# Transport of scalar radical measures by conjugation

The equivalence `conjugatedRadicalEquiv` first identifies the radical of a
standard parabolic with its image in the ambient general linear group, then
conjugates by an invertible matrix \(g\). Both maps and their inverses are
continuous.

The measure `conjugatedRadicalMeasure` is the pushforward of the scalar entry
measure under this equivalence, multiplied by an extended nonnegative scalar.
With Borel measurable structures on both radicals and the ambient general
linear group, its image in the ambient group is the scaled pushforward under
\(u\mapsto gug^{-1}\). The conjugation equivalence and the inclusion are
measurable, so the pushforward along their composite gives this formula.

When the scalar measure is additive Haar and the scalar ring is locally
compact and second countable, with the indicated Borel measurable structures,
the transported measure is Haar for every positive finite scaling factor.
The proof applies the block product Haar theorem and transports the result
through the topological group equivalence. Right invariance follows from the
block product right-invariance theorem because the equivalence intertwines
right translations.

For the integral mass formula, the scalar ring is a second countable
commutative topological ring, with Borel measurable structures on the ring
and both radicals. The subring \(O\) is measurable and its ambient integral
subgroup is open and contains \(g\). Conjugation by \(g\) therefore preserves
membership in the integral subgroup. For a sigma-finite scalar measure \(\mu\),
the transported mass of the integral part is the scaling factor times
\(\mu(O)^{\sum_{i<j} n_i n_j}\).

## Provenance

The equivalence uses `unipotentAmbientEquivContinuous` in
`Langlands.Group.GL.ParabolicQuotient`. The measure identities use the Haar
and integral-mass formulas of `Langlands.Group.GL.BlockUnipotentProductMeasure`
and `Langlands.Group.GL.BlockScalarRadicalMeasure`.
