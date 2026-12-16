# Simultaneous globalization of discrete series

`Langlands.TraceFormula.kpSimultaneousGlobalization` proves
`KPSimultaneousGlobalizationStatement`. Let $K$ be a number field with compact
additive adele quotient. Prescribe irreducible square-integrable representations
of $\mathrm{GL}_{r+1}(K_v)$ at distinct places in a finite indexed family of
finite places. Assume one of them is supercuspidal. There is a cuspidal
operator realization with unitary central character, trivial on the positive
split centre, and a spectral presentation with irreducible admissible finite
components. Each prescribed component occurs up to a unitary determinant
twist trivial on local units. At every other finite place the realization has
a nonzero vector fixed by the local integral subgroup. The vector can depend
on the place.

This is a consequence of the local selection and global trace theorems in the
Library. Choose the test from `kpSupercuspidalSelection` at a supercuspidal
place and use `kpDiscreteSeriesSelection` for the remaining indices. Extend
this family by zero and take the image of the index set as the finite set of
places. Only there does the global tensor use the specified functions. Its
other finite factors are integral subgroup indicators.

The determinant norm on the support of each selected test is one. The
residue-normalized absolute value equals the completion norm by
`normalizedAbs_eq_completion_norm` and independence of the topological data
in the canonical norm formula. Thus `kpGlobalTensorTrace` applies to these
tests with their nonvanishing regular elliptic orbital integrals near one and
one vanishing constant term condition. The resulting trace gives a single
summand by `kpGlobalSummand`. At each prescribed place its distribution is
nonzero on the selected test. Local unitarizability and genericity follow from
`cuspidalUnitaryLocalUnitarity` and `exists_generic_at_completion`, so the
selection property yields all the required twists on this same summand.
