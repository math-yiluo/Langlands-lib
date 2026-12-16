# From identity-component limits to transformed induction

`IsFineComponentLimit` records a limit of discrete series of the identity
component with a particular Cartan, parameter and positive system, such that
none of the singular root reflections is realized in the full group. It is
the parameter condition from `IsFineLimit` applied directly to a representation
of the identity component. This is an internal criterion for using connected
character identities in the transformed induction of Shelstad, *Orbital
integrals, endoscopic groups and L-indistinguishability for real groups*, §3.7.

A compact root has a reflection representative in the full group by
`compactRootReflectionInFullGroup_spec`. Thus every such limit is regular on
compact roots and in particular nondegenerate. Its compact Cartan transports
along the Lie algebra equivalence to a compact Cartan in the full group.

## Passing to the full group

`isFineLimit_of_restrict_sum` starts from an irreducible representation whose
restriction is a finite orthogonal sum of fine component limits. The images
of the isometries are closed invariant subspaces and form an internal direct
sum by orthogonality and surjectivity. Transport each limit to the image by
equivalence. At least one image is nonzero, and the same Cartan and parameter
on that image give the required reflection condition.

For any unitary representation with this restriction property,
`exists_fine_limits_of_restrict_sum` applies the subgroup decomposition
of `OrthogonalSumRestriction`. Each irreducible full summand restricts to a
finite sum drawn from the given family, so the previous argument applies to
each summand. This works even if distinct component limits combine in a
single full summand. No equality of the two sum lengths is asserted.

## Application to imaginary induction

For an irreducible unitary coefficient and imaginary exponent the induction
is nonzero and unitary on a group of inner type. If its restriction has the
above decomposition, the indexing family is nonempty, giving a compact
Cartan. Use a cuspidal pair with full Levi to realize each full summand
by induction from a fine limit at exponent zero. This proves
`exists_fineInductionSum_of_componentLimits`, with the component models
in the coefficient universe. Under `IsConnectedRealPoints`, the equivalence
with the singular coroot formulation in `CayleyRefinement` then gives
`hasCayleyDecomposition_of_componentLimits`. The restriction decomposition
and the exclusion of singular reflections are inputs to this implication.
