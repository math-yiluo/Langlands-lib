# The full centralizer and the ordinary unit normalization

Let \(M\) be a reductive integral model over the integers of a
nonarchimedean local field \(F\), with residue field \(k\). Suppose
\(x\) lies in its hyperspecial Lie lattice and is regular on the generic
fibre, in the sense that its discriminant is nonzero and its full
centralizer is a maximal torus. Suppose the dimension of this torus is
at most \(n\) and `Weighted.eventualBound n < ringChar k`. Then
`regularReduction_iff_discriminantFactor` proves
\[
  \bar x\text{ is regular in the same sense on the special fibre}
  \quad\Longleftrightarrow\quad
  \texttt{lieDiscriminantFactor}\ F\ x = 1.
\]
The right side means that the normalized absolute value of the Lie
discriminant is one. The forward direction is proved in
[RegularReduction](RegularReduction.md) without a prime bound.

## From a toral element to a torus centralizer

For the converse, [RegularReductionConverse](RegularReductionConverse.md)
provides a maximal torus \(T\) whose Lie image contains \(\bar x\) and
equals the Lie algebra of the scheme centralizer \(C\). In particular
\(T\to C\) is a closed subgroup inclusion. The issue is whether \(C\)
has any additional components.

`isIso_torusFactor_of_dimension` treats a toral element over an
algebraically closed field. It is semisimple because the torus splits,
so its centralizer is smooth. For smooth affine groups,
`topologicalKrullDim_le_finrank` and
`finrank_kernel_cast_le_topologicalKrullDim` identify the dimension of
the group with its Lie dimension. Thus the dimension of \(C\) is the
rank of the character lattice of a split pinning. The estimate
`PrescribedDiagrams.Realization.coxeterBound_le_rank` applied to the
pinning gives `Ngo.GoodCharacteristic` from the specified prime bound.
By [`Ngo.regularCentralizerPaths`](../../Ngo/RegularCentralizerPathsProof.md),
each rational point of \(C\) is joined to a central point through a
finite chain of connected families in \(C\). The center lies in \(T\)
because the maximal torus is self-centralizing. Hence
[`SubgroupFunctor.connectedFamilies`](../../GroupScheme/ConnectedFamiliesProof.md)
makes the map on connected components from \(T\) onto \(C\) surjective.
It follows that \(C\) is connected. A proper smooth closed subgroup
would now have smaller dimension, so the inclusion is an isomorphism.

`ToralWithMinimalKernel.regular` applies this argument after extending
the residue field to its algebraic closure. The extension preserves the
Lie dimensions of both groups, the torus stays maximal, and the
centralizer still represents the centralizer of the extended element by
`elementCentralizer_isRepresentedBy_baseChange`. The isomorphism descends
by faithful flatness. The required nonvanishing of the special
Lie discriminant and the dimension bound follow from
`hyperspecial_factor_eq_one_iff_dimension`.

## Application to matching pairs

`RegularReductionNormalization` prescribes the value one for the factor
on matching pairs whose ambient vector is integral with regular reduction.
For the quasi-split ambient group of [OrdinaryUnit](OrdinaryUnit.md),
`lieCentralizerDimension_eq_pinnedRank` equates the Lie centralizer dimension
on each regular orbit to the rank of the pinned cocharacter lattice by
extending the two maximal tori to the pinning field. `OrdinaryGeometry`
supplies generic regularity on each matching pair. Under the above prime
bound, `regularReductionNormalization_iff` therefore identifies this
normalization with the unit-discriminant premise of `OrdinaryUnitStatement`.
This compares two conditions on the given factor. It does not construct a
factor or prove a transfer identity.
