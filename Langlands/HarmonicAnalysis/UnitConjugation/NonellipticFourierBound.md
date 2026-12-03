# The nonelliptic branch of the regular orbital Fourier bound

For the Fourier data and regular orbital measures of Theorem 6.1,
`NonellipticFourierBoundStatement` assumes that the source is nonelliptic
and that the theorem holds for all semisimple algebras of strictly smaller
finite dimension over the same field. It supplies a locally integrable
Fourier density with pointwise discriminant-weighted bounds on compact sets.

A nonelliptic source commutes with a noncentral idempotent \(e\). Its Levi
centralizer is a semisimple algebra of strictly smaller dimension, in which
the source is regular. Transport centralizer Haar to the Levi stabilizer
and form its compatible quotient measure. Compact Iwasawa factorization
and the upper-corner change of variables identify the ambient orbital
integral tested on a Fourier transform with the Levi orbital integral
of the Fourier transform of the averaged constant term, up to a nonzero
constant. The Levi pairing is the restriction of the ambient pairing and
is nondegenerate by the block decomposition.

The induction hypothesis represents the Levi Fourier orbital distribution
by a weighted density. `idempotentParabolicWeightedDensity` passes its compact
bounds to the ambient representation. Dividing by the Haar factorization
constant yields the requested density of the ambient Fourier orbital
distribution.

This is the idempotent-parabolic form of Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, AMS, 1999, Lemma 6.4, printed p. 38,
using the weighted descent of Corollary 1.14, printed p. 10.
The proof uses `idempotentParabolicOrbitalIntegral` for the averaged constant
term identity and `idempotentParabolicAveragedFourier` for its compatibility
with Fourier transforms.
