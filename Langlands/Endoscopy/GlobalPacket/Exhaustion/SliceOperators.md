# Local operators and a continuous trace table

`AdmissibleFactors` supplies strongly continuous isometric local actions on
Hilbert spaces, indexed by arbitrary local occurrence sets. Its hypotheses are
compact admissibility on `sliceCompact` at infinity and finite-dimensional
fixed spaces for every open subgroup at each finite place. Outside a specified
finite set the integral subgroup fixes exactly the distinguished line for an
occurrence in $U$, and fixes only zero for every other occurrence.
These are representation-theoretic inputs. No uniqueness or pairing condition
on $U$ is part of this definition.

`AdmissibleFactors.op` uses the given local Haar measure in the strong integral.
Fix a `HeckeStage` $X$ over a number field with affine, locally finite type
structure morphism. Supply ordinary discrete data `HeckeDiscrete X` separately,
including the triviality of the central subgroup and integrability of the tests.
The seminorm identity in `SliceFamily` alone cannot certify integrability
because the integral is totalized.

For an initial finite set $S_0$ of finite places, fix `AdmissibleFactors`,
`AdelicHaarFactors` for `sliceUnits X` and `slicePlaces S₀`, and a `SliceFamily`
for the same $S_0$ and a choice of symmetries. Assuming `LocalActionStatement`,
`LocalRangeStatement`, `SliceBoundsStatement` and `SliceTraceStatement`,
`SliceOperatorsStatement` asserts that for each parameter space of this
family there are common finite-dimensional subspaces indexed by places
and local occurrences, and a continuous linear table indexed by tuples of
infinite occurrences. The assertion `AdmissibleFactors.OnSlice` applies to
every normalized presentation of a generator with the specified finite factors.
It gives the integral identities, containment of the displayed operators'
images in the corresponding spaces, the projection or zero formula off the
displayed set, and the product of the infinite operator traces as the table
entry at each tuple.

This internal result prepares the restricted
product calculation for Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, and Mok, arXiv:1206.0882v5, §2.5, pp. 34–35.
It does not assert that any given packet has these local realizations.
