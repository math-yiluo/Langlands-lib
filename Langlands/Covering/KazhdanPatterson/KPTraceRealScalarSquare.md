# Positive central elements of a real arithmetic double cover

The two maps used here come from comparing a central average on the
cover with a scalar average on the linear group. At an infinite place
with completion $F$, `archCentreProj` sends the centre of the arithmetic
double cover to the linear group by projection. The map `archScalarSquare`
sends $a\in F^\times$ to $a^2 I$. Both kernels are finite, by the finite
coefficient group and the finiteness of square roots of unity respectively.
The local Bruhat scalar lift `kpInfiniteScalarLift` projects to this scalar
square by compatibility of the Bruhat equivalence with projection.

At a real place, `archCentreProj_mem_iff` proves that a central element
projects into the image of `archScalarSquare` if and only if its real
projection has positive determinant. In particular this preimage is open.

Indeed the real quadratic Hilbert symbol is trivial against every second
argument exactly when the first argument is positive, as one sees by
pairing a negative element with itself. The positive units are precisely
the squares by the real square root. Hence the arithmetic pairing has
square radical via the real place isomorphisms. In Bruhat coordinates,
`exists_scalar_power_of_mem_center_of_det` now applies to any central
element with square determinant and gives a scalar square. The converse
follows by taking determinants of scalar matrices. The determinant test
agrees with the one in the spin model by compatibility of projection and
change of coefficients.
