# Proof of the ordinary unitary Whittaker test

`unitaryFiltration` proves `UnitaryFiltrationStatement`.

Use the local norm and its spectral extension to the quadratic field.
Give matrices the maximum entry norm. Ultrametricity makes this norm
submultiplicative. Apply `adjointChart` for the pairing and the chart
equivariance, and `unitaryProjection` for the shift, commutator, triangular
projection and polarization.

Apply `signedDirections` to the base field character scaled by \(c/2\).
The principal cocharacter is fixed by the signed twist, so
`mem_groupOf_iff_fixed` lets it take values in the unitary group.
Closedness of the two triangular subgroups and local constancy of the
character pull back along the inclusions. The near-zero formulas pull
back along the Lie algebra inclusion as well. Entrywise comparison
identifies the positive and opposite conditions with \(qy=y\) and \(qy=0\).
The adjacent-entry formula for \(\beta(x,y)\) converts the inverse
character to `inversePhase`, including the factor \(t^{-2}\).

Apply `signedContraction` in the entire matrix space with the identity
coordinate equivalence. The adjoint action restricted to the Lie algebra
is continuous and linear by `unitaryAction` and `unitaryLinearAdjoint`.
Its norm on each vector is computed in the ambient space, so both
estimates restrict directly. The convergence on \(U\) follows from the
ambient convergence by the subgroup topology.

With these data `ordinaryFiltration` gives the lattice and the powers of
the contracting scalar. Apply its last implication with the given volume
and orbit formulas.
