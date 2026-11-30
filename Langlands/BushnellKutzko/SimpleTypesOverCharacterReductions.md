# Finite layer reductions over a common simple character

`exists_relativeUnit_mul_simpleJOne` uses `J = U(𝔅) J¹` to choose
a source relative unit in the coset of each target relative unit
modulo the common `J¹`. By
`sub_apply_mem_next_lattice_of_mul_simpleJOne`, their two actions
agree on each target layer because `J¹` lies in the first congruence
subgroup of the common order.

`exists_relativeUnitLift` lifts the ambient relative units to units
of the relative chain with the same actions on the underlying space.
`exists_layerReduction_of_lift` gives their reduction in prescribed
bases. When the layers are matched by semilinear equivalences,
`layerReduction_eq_of_comparison` uses the transported bases and the
formula on representatives to identify the reduction matrices
entry by entry. The source units commute with the source field units
used to match the layers. Agreement modulo the next lattice gives
the action identity in transported coordinates.

`exists_layerReduction_of_characterPair_eq` applies this construction
using the common relative period, the translation between the
chains and the single residue field isomorphism obtained from the
character normalizer. It returns one cyclic permutation of the
layers, new bases, and the layer reduction in those bases. Its matrix
comparison applies to each pair of relative units in the same `J¹`
coset. This realizes the comparison of finite factors in
Bushnell–Kutzko (1994), (3.4), printed pp. 124–125.
