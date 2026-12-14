# A single comparison for existence at every finite place

This is a conditional version of the extraction in Flicker–Kazhdan, *Metaplectic correspondence* (1986), §28, pp. 105–106. It retains the two local types selected by the source tests. This gives a conclusion at the auxiliary places directly, without changing their order.

For a finite set $T$, `KPTraceCoverData.HasLiftUniqueOff` requires a genuine discrete subspace in the specified central character lifting to the given cuspidal realization at every finite place. Any genuine discrete subspace in that character lifting at every place outside $T$ must equal this one.

`liftUniqueOff_of_sourceRow` uses two auxiliary places $a,b$ outside $T$ and fixed-centre targets there and throughout $T$. The ordinary targets at $a,b$ are essentially square-integrable. The orthogonal family and its local models satisfy the properties in `exists_fixedCentreSpectrum`. The comparison hypothesis is `HasKPSourceRow` for the indicator of simultaneous equivalence to the two covered auxiliary targets and for the product of the covered target traces on $T$.

By `globalLift_iff_target_equiv` the indicator selects precisely the members lifting at $a,b$. Product trace multiplicity one gives one such member and identifies all its models on $T$. The same local criterion gives lifting on $T$, and the family's defining condition gives it elsewhere. For uniqueness, a competitor lifting outside $T$ is isotypic for the two auxiliary targets by `globalLift_iff_target_isotypic`. Their ordinary targets give the required ellipticity, so the family spans the competitor. Lifting at both auxiliary places is invariant under unitary equivalence by transport of isotypy. Hence `IsKPDiscreteFamily.eq_of_single` gives equality as subspaces.

The comparison is an input. Uniqueness here requires the competitor to lift at both auxiliary places. Ellipticity there alone does not enter as a substitute for that hypothesis.
