# Extending a prescribed Steinberg kernel character

`KPCommutatorData.extend` builds a system for the adjusted commutator over an
infinite field. It takes a pairing $H$ with skew symmetry whose inverse satisfies
the Steinberg relation, an exponent of the coefficients nonzero in the field,
and a specified kernel character sending the defects to $H^{-1}$ in one rank.
The aim is to use the block formula in larger matrix groups while retaining this
precise choice of cocycle in the original group.

For type A rank at least two, the construction uses `TypeAKernel.ker_le_center`
and `exists_typeASteinbergKernelHom` applied to the inverse pairing. In rank
one, centrality comes from `typeARankOneMatsumotoKernel`. Both roots of the
rank-one system map into the first two positions in rank two via
`TypeAKernel.rankOneHom`. Expanding the defect words gives the common defect
`TypeAKernel.d` there, by `typeASteinbergDefect_val_eq_d`. The normal-closure
presentation of the kernel shows that this homomorphism sends the rank-one
kernel into the rank-two kernel, so one can restrict the rank-two character.
In rank zero there are no roots and the kernel is trivial by the same presentation.

The definition updates the resulting family at the prescribed rank. The lemma
`extend_cocycle` identifies the untwisted cocycle there with the given one.
