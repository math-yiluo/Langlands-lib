# Split orbits with coincident powers

`OrbitVanishesAway v x F η` records that the ordinary orbital integral
vanishes and that the same holds with a single real orbit weight at
any place other than the infinite place `v`. It uses the Bochner integral
and makes no assertion about integrability of arbitrary weights.

`orbitVanishesAway_of_slice` derives this condition for a regular
semisimple element from vanishing of the archimedean orbital integral
and of each slice at `v`. The ordinary integral and a weight at a finite
place are handled by the product evaluation of `KPJointLinearEvaluation`,
including the finite place in the chosen finite set when necessary. For
another infinite place the proof integrates first at `v` by the slice
lemma of `KPJointSliceVanish`.

For a regular diagonal pair whose positive `n`th powers coincide, the
images of the entries in the archimedean model are distinct by injectivity.
Their norms have equal `n`th powers, hence are equal. This proves
`equalModulus_of_split_collision`. The signed test with cancelling place
masses therefore meets the two archimedean vanishing conditions under
split scalar matching. `orbitVanishesAway_split_collision` applies the
preceding argument with the common diagonal centralizer measures. The
weight at the distinguished place itself is left unrestricted.
