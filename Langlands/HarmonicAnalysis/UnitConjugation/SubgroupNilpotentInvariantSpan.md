# Nilpotent orbital spanning for subgroups of units

`LieAlgebraSubgroupNilpotentInvariantSpanStatement` asserts that absolute
convergence of nilpotent orbital integrals implies finite-dimensionality
and spanning by nilpotent subgroup orbital distributions for the space of
subgroup-invariant distributions supported on the nilpotent cone. The
algebra is finite-dimensional semisimple over a characteristic-zero
nonarchimedean local field. The subgroup \(\Gamma\) is open, normal and of
finite index in the unit group.

`lieAlgebraSubgroupNilpotentInvariantSpan` proves the assertion. Take
representatives for the full nilpotent orbits and representatives for
the quotient of the unit group by \(\Gamma\). Conjugating each nilpotent
representative by the coset representatives gives a finite list meeting
every subgroup orbit. At each point of that list, restrict the convergent
orbital measure to the open cell for the subgroup.
`image_conjugationOrbitHomeomorph_subset_support_orbitalDistribution_restrict`
shows that every point of the orbit lies in the support of this
distribution. The distribution is invariant by right invariance of the
restricted measure and supported on the orbit closure.
`Distribution.finiteOrbitDistributionSpanning` then gives containment
in the span of the finitely many chosen subgroup orbital distributions.

This is the subgroup version of the spanning argument in Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups* (1999),
Lemma 3.3, printed pp. 19–21, with the finite orbit splitting used for the
subgroup setting of §4.
