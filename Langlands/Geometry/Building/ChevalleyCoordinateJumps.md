# Affine jumps in normalized Chevalley root coordinates

The jump formulas in Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Fact 6.5.1, p. 230, use an additive field coordinate
in a nonmultipliable direction and a quadratic unitary chart in a
multipliable direction. The lemmas take the unshifted depth equalities
of Construction 6.1.17, pp. 205–206, at the given point as hypotheses.
They use the membership criteria of Definition 6.3.4, p. 218, to turn
these equalities into affine jump formulas.

`IntegerValuationBuildingData.mem_extendedAffineRoots_iff_exists_value`
identifies an extended affine root of prescribed derivative with a finite
value of the corresponding root group. It uses the affine functional
attached to a reflection pair and uniqueness given the derivative and a
value at one point.

`IntegerValuationBuildingData.rootFieldAffineJumps` uses the attained
finite field values for extended roots. The ordinary-root test has trivial
quotient subgroup in this direction, so the same lattice occurs.

`IntegerValuationBuildingData.unitaryRootAffineJumps` applies the
quadratic coordinate jump formulas to the root-field tower. The
unshifted coordinate depths give extended roots on the full unitary
group, ordinary roots on the quotient by the zero-first-coordinate
subgroup, and doubled ordinary roots on that subgroup. Subtracting half
the trace-one correction of Construction 6.1.18, p. 206, in the
original direction gives lattices with steps \(v_\beta/2\) and
\(v_\beta\), respectively. Subtracting the full correction in the doubled
direction gives `unitaryDoubleJumpLattice`. This set consists of all
integral multiples of \(v_\beta\) when the two root-field steps are equal,
and of the odd multiples of \(v_\beta\) otherwise.
