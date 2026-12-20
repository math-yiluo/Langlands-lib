# Whittaker preservation for an individual normalized map

`PreservesAtZero` expresses the comparison on a single map $R$ between
the original and permuted induced models. For each source vector $f$ it reads
\[
  \Omega'_0(\operatorname{source}_{w\pi,0}(Rf))
  =\Omega_0(\operatorname{source}_{\pi,0}(f)).
\]
Here `source` passes from the block induction to the section model.
The permuted zero parameter is definitionally zero. The predicate depends
only on the map and the two families of functionals.

This is a conditional reduction of the nonarchimedean block comparison in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Theorem 1.8.1(2), p. 27. It uses the
coefficient reduction and permutation cancellation of §§2.1–2.4,
pp. 36–44, in the form of `BlockLine.Operators.ChamberEquation.twisted`.
The integral identity `ChamberCoefficient` remains a hypothesis.

For irreducible tempered blocks, `Operators.of_value` presents a given
normalized value by rational families and a table of factors. The lemma
`PreservesAtZero.of_normalized` applies the comparison for that presentation
and transports it along equality of the two maps. The comparison it needs
is `ValueEquation` with scalar one, whose left side simplifies by `one_mul`.

For both matching conditions the target Jacquet family uses the inducing
functional transported by the inverse tensor reindexing. Under ordinary
matching of each block with the block at its image, `ChamberCoefficient.stable`
uses `ChamberEquation.stable` to supply the comparison for every presentation.
Under matching with the pinned twist of the block at the reversed image,
`ChamberCoefficient.twisted` uses `ChamberEquation.twisted` instead.
The latter proof first identifies the supplied Borel measurable space on
the ambient GL with the canonical one. Its conclusion is `TwistedWhittaker`,
before the choice of an extension on the inducing space.
