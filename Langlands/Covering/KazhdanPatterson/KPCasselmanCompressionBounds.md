# Strict local spectrum for compact compression

Let a compact open Iwahori subgroup be adapted to a contracting element of
the Levi. Compact compression on the fixed vectors descends to the action
on radical coinvariants. Multiplying the operator by the value of a
character of the Levi at the element gives the same intertwining identity
for the twisted Jacquet action; for normalized Jacquet modules the
character is the inverse half modulus.
`hasStrictLocalSpectrum_smul_compressedAction` states the resulting
transfer of strict local spectra.

Apply a polynomial with roots of norm less than one to a fixed vector,
using the polynomial for its image in the normalized Jacquet module. The
value lies in the kernel of the quotient map. That kernel is the union of
the kernels of powers of compression, so a power of the normalized
compression kills the value. Multiplying the polynomial by the
corresponding power of \(X\) adds only zero roots. The result is a strict
local spectrum statement for the compressed operator, with no global
dimension hypothesis on the fixed vectors.

For a finite commuting family of such operators, choose annihilators for
the one vector in the coefficient. The joint kernel of those polynomials
is invariant under every operator, and the operators restrict to integral
elements on this kernel. They therefore generate a finite-dimensional
algebra on the kernel. Evaluating that algebra on the chosen vector gives
a finite-dimensional invariant coefficient space. Its generator eigenvalues
are roots of the corresponding annihilators. The finite-dimensional
lattice bound gives a product of strictly decreasing geometric factors
on all nonnegative powers
(`exists_latticeCoefficient_bound_of_strictLocalSpectrum`).

`scaleNaturalLattice` multiplies the action of each lattice point by
the corresponding product of powers of fixed complex scalars, one per
generator. `exists_weighted_latticeCoefficient_bound` takes these scalars
to be nonzero (units of the complex numbers). When the scaled generators
have strict local spectra, dividing the radii by the positive norms of the
scalars gives radii for the unscaled action. Their squares, multiplied by
the squared norms of the scalars, are strictly below one. Nonvanishing is
essential: with a zero scalar the scaled generator is zero and carries no
information about the unscaled action. In the application the scalars are
the inverse half moduli.

This is the single-ray coefficient step in the sufficient direction of
Ban and Jantzen, Theorem 3.4, using the actual quotient and compression
maps.
