# Negative ordinary exponents and the extremal face

`ParabolicPair.nonzero_extremal_face` refines the projection argument of
`ExtremalChamberFace`. If a member of the finite set of exponents has negative
real part on the closed chamber, the extremal direction $H$ cannot vanish.
Indeed, at zero all exponents tie and every chamber direction is feasible,
so the variational inequality would force every exponent to be nonnegative.
On the chosen face, testing both signs identifies the real part of the
restriction with the negative trace dual of $H$. Testing lifts of directions
in the zero Levi chamber gives nonnegativity for the complementary exponents.

`BifiniteInduction.growing_dual_of_negative` applies this result to the
ordinary normalized minimal exponents of an irreducible module with
finite-dimensional minimal coinvariants. Following `ExtremalZeroLeviQuotient`,
it takes an irreducible quotient with the selected split character. Joining
exponents gives the nonnegativity required by the assumed tempered realization
criterion on the zero Levi. The quotient map followed by the equivalence to
the realization supplies a parabolic coinvariant map. For its parameter
$\nu$ the Hermitian dual parameter $-\overline\nu$ has real part trace-dual
to $H$. Testing root duals puts it in the positive cone and evaluating on
$H$ gives a strictly positive value by positivity of the trace form on the
split part.

The extremal argument follows Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups* (2000),
IV.3.4–3.5, printed pp. 82–83.
