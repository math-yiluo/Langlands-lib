# Locally uniform limits of Borel constant terms

`BorelConstantTermPreservesLocallyUniformLimits` expresses the limit property
proved by `tendsto_borelConstantTerm_of_tendstoLocallyUniformly`.

Let \(K\) be a number field with compact additive adelic quotient
\(\mathbb A_K/K\). The covering group has continuous multiplication. Take an
additive Haar measure on \(\mathbb A_K\) for which a fundamental domain of the
principal adeles has measure one. Fix a continuous upper unitriangular lift
compatible with the block lifts and the rational splitting.

Suppose a family of complex-valued functions on the cover is eventually
continuous and invariant under the lifted rational upper unitriangular group.
If it converges locally uniformly to a continuous function with the same
invariance, its Borel constant terms converge at every point to the Borel
constant term of the limit.

The proof uses `borelConstantTerm_eq_patternIntegral` for the family and the
limit. For a fixed evaluation point \(g\), the integrands evaluate the original
functions on the image of the upper unitriangular domain under \(x\mapsto l(x)g\).
The domain lies in a compact set, whose image under this map is compact.
Local uniform convergence gives an eventual uniform bound for the difference
of the integrands on that compact image. The covolume-one normalization of
scalar Haar measure gives total mass one for the restricted entry measure by
`patternAdeleMeasure_domain`. The same bound then holds for the norm of the
difference of the integrals. This derives the limit comparison from the compact
containment and measure normalization in `UnitriangularPatternDomain` and the
integral formula in `GenuineBorelAverageComparison`.
