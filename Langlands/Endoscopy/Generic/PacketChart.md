# The connected coefficient at the sign of a table place

`Langlands.Endoscopy.Generic.PacketChartStatement` specializes the
regular germ calculation of AGIKMS, Appendix D.3, pp. 183–185, to a
specified `TablePlace` over a nonarchimedean local field of
characteristic zero. The conclusion concerns the sign of the given
word. It does not assert that such words cover all components.

Take a family of connected packets containing the source key and both
keys of the chosen ordered splitting. Fix a source Whittaker datum, a
realization of the external tensor products, and three table charts
using the base data on the two factors. Assume the nonarchimedean
group instances for the source and the product. For one additive
character take the three character germ models, the tensor expansion,
continuous actions commuting with scalars, and `OrbitFiber` for the
three invariant maps. These fibres come with quotient orbital integrals
and separation of the regular orbits from one another and the lower
orbits.

At the distinguished source index and at **every** regular index on
each side, require `WhittakerLattices` for the corresponding datum and
`WhittakerSource` for every member of the relevant packet. The latter
allows the relevant double coset criterion, a commutative group, or a
nonzero map from a proper induction with the specified Bruhat and Levi
hypotheses of `PacketOrbit`. The individual bound on the packets is
derived using these sources.

Assume symmetry of each model for its chart involution, with trivial
involution for groups of kind other than even orthogonal. On the table
group the action and the partial chart must be the transports of those
on the source, with the same chart domain. Require `CalibratedTensorTests`
for this chart, the two factor charts and the given pairings and
measures. These tests include the Kottwitz relation, the distinguished
normalized nilpotent factor and the ordered orbital tests for the same
choice of regular coefficients.

Then `TableOrderedInputs` holds and every member of the source has
Whittaker multiplicity at most one. With `ProductECR` for the full
packet at the chosen datum and `LowerUnique` for the two keys, this
gives an `OrderedWitness`. If the source is tempered and the sign is
connected with nonzero class, `SplitValue` follows. The sum of the
pairing values of the generic members at each associated connected
lift is one. The statement assumes the geometric and transfer data and
makes no assertion of genericity for a singleton packet.
