# Extracting a cuspidal summand with controlled finite level

`Langlands.TraceFormula.kpGlobalSummand` proves `KPGlobalSummandStatement`.
Over a number field in `Type` with compact additive adele quotient, suppose
a tensor satisfies `HasNonzeroCuspidalGlobalTestTrace` for $\mathrm{GL}_{r+1}$.
Then a single cuspidal realization has unitary central character and is
trivial on the positive split centre. It has a spectral presentation with
irreducible admissible components at all finite places. At each prescribed
place the local distribution character of that component is nonzero on the
prescribed test for some Haar measure. At each other finite place the
realization has a nonzero vector fixed by the integral subgroup. This last
vector may depend on the place.

## Derivation

The proof extends the compressed trace argument of
`CyclicInductionAuxiliaryGlobalSummand` to every finite place. First extract
an irreducible summand with nonzero compressed trace, realize it by forms,
and choose a spectral presentation. Unitarity follows from the form class
map. To check triviality on the split centre, the forms descend to the
positive rational quotient for the scalar torus. Independence of the
positive rational subgroup from the chosen split component identifies this
subgroup with the one containing the canonical positive scalars.

For any finite place $w$, insert $w$ in the prescribed set if needed,
assigning the integral subgroup indicator there. The identity
`finiteSchwartzTest_padFiniteTensor` preserves the full test under this
operation. Remove the factor at $w$ from the product. The remaining factors
are invariant under right translation at $w$, so
`GlobalizationIdentification.exists_distribution_ne_zero_of_compressedTrace`
gives a nonzero local distribution on this factor for the same summand.
Outside the original set, `Character.distribution_subgroupIndicator` then
implies positive dimension of the integral fixed space. The injective
intertwiner from the presented component into the local restriction gives
the claimed fixed vector in the realization.
