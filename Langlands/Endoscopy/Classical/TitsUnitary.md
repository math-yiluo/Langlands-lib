# Absolute coordinates of the quasi-split unitary groups

Use p-adic fields $E/F$ with $E$ quadratic over $F$. In
`Langlands.Endoscopy.ClassicalTits.Unitary`, `frame F E b n` reads the
actual matrix of `QuasiSplitUnitary.points F E b n` over $E$. The family
parameter $b$ selects size $r=2n$ or $2n+1$. These are the unitary groups
of the signed antidiagonal in `UnitaryJacquetCell`. The algebraic group is
connected.

`level b c` uses type A on all $r$ coordinates, with level the negative of
the full sequence of cut labels. The descent involution is negative reversal,
as follows from conjugate inverse transpose in the antidiagonal basis of
AGIKMS A.3, pp. 140–142. A valid type A Weyl element has no sign changes.
Commuting with descent amounts to commuting with reversal. A permutation can
thus exchange a GL block with the reflected block of another even though the
absolute action has no sign bits.

`Unitary.GeometryStatement` asserts realization and exhaustion of the
split central lattice for each `QuasiSplitUnitary.standardParabolic F E b c`,
and `Frame.Transport` for every ordered pair of flags in the same group.
Thus the prescribed type A matrix for each based relative permutation
must belong to the unitary group and carry the two actual Levis onto one
another. The lattice refers to cocharacters over $F$. The matrix formula
for evaluation in `Frame.Represents` uses the image of the parameter in $E$.

These are the unitary geometric inputs to the product law in AGIKMS §1.7,
pp. 23–24, and A.6, p. 153. `Unitary.correction` applies the construction
of `TitsProduct` to the resulting standard parabolics given the geometry
and product statements. The resulting `Correction` contains the three-lift
product, the integral exponent and the inverse discrepancy formula.
