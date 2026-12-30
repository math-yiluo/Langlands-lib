# Comparing derived dimensions in endoscopy

`Langlands.Endoscopy.Global.Realization.derivedDimension_le` applies
[`derivedDimensionReduction`](DerivedDimensionReductionProof.md).
For a realization of an endoscopic datum, it compares the Lie dimension of
the derived group of the realization with that of each ambient component.
In the case of equality it proves that the quasi-split inner form is
isomorphic to the endoscopic group.

The reduction uses
[`matrixMaximalTorusConjugacy`](../../Stabilization/StandardModel/MatrixTorusConjugacyProof.md)
and [`semisimpleCentralizerTorusCentralizer`](../../Stabilization/StandardModel/SemisimpleCentralizerTorusProof.md)
to put both sets of dual roots on one lattice. The dimension formula
[`derivedLieDimensionCoroot`](../../GroupScheme/Lie/DerivedCorootDimensionProof.md)
expresses each derived dimension as the number of those roots plus the rank of their span.
Inclusion gives the inequality. Equality of dimensions forces equality of
the finite root sets, since the ranks can only increase under inclusion.
By [`matrixRootSubgroupGeneration`](../../Stabilization/StandardModel/MatrixRootSubgroupGenerationProof.md),
the common torus and root subgroups generate the ambient dual group, so the
two dual groups coincide. Comparing the outer actions on the dense image of the Weil group
allows [`dualGroupQuasiSplitDetermination`](../../Stabilization/Elliptic/DualGroupQuasiSplitDeterminationProof.md)
to identify the two quasi-split groups.
