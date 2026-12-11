# The standard face for nonnegative normalized exponents

`ParabolicPair.temperedChamberFace` treats a nonempty family of split exponents
whose real parts are nonnegative on a closed minimal chamber. There is an
exponent and a standard face such that the exponent restricts to a purely
imaginary character on the face split part. Every exponent of the complementary
zero Levi that joins this character to an exponent in the family has strictly
positive real part on every nonzero vector of its closed chamber.

The proof maximizes the number of positive restricted roots at a closed-chamber
point where one exponent has zero real part. The split part of its face is the
common kernel of the roots that vanish there. Small shifts in both signs of a
vector in that kernel stay in the closed chamber, so nonnegativity forces the
selected exponent to have zero real part on the split part.

For a complementary chamber vector, the zero Levi root comparison gives a
small positive shift in the closed minimal chamber. Its joined exponent is
nonnegative there. If the complementary exponent vanishes on the vector, an
intermediate point on the shift also has zero real part for the joined exponent.
The roots positive at the chosen point stay positive at the intermediate point.
Maximality forces all the remaining roots to vanish there, so they also vanish
on the shift vector. That vector lies in the face split part and in the kernel
of the projection onto it, hence it is zero.

This is the face selection and strictness argument of Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), Chapter IV, Lemma 3.5, printed p. 83. The
proof uses maximal support of a chamber point at which a real exponent
vanishes to implement the selection in restricted-root coordinates.
