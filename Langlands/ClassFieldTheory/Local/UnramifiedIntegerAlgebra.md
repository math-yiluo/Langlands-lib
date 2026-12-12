# Étale integer algebras of unramified local field extensions

`UnramifiedIntegerAlgebra K L` states that if the given continuous
finite extension of local fields has ramification factor one, its ring
of integers is a finite free étale algebra over the base integers.
The map on rings of integers is the restriction of the given field
inclusion. The fields may have distinct universes.

The local integer extension is finite and torsion-free over a discrete
valuation ring, hence free. The formula
`map_maximalIdeal_eq_localRamificationFactor` identifies the extension
of the base maximal ideal with the maximal ideal upstairs when the
ramification factor is one. The residue extension is separable since
the residue fields are finite. The criterion
`Algebra.FormallyUnramified.of_map_maximalIdeal` then gives formal
unramifiedness. Flatness and finite presentation give étaleness.

These integer algebras provide the coefficient extensions used in the
unramified setting of J. Tits, *Reductive groups over local fields*,
§1.10, pp. 36–37, and §3.8.1, p. 55.
