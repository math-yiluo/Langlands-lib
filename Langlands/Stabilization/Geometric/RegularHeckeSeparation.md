# Separation of regular orbital integrals

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 39–41, (3.10)–(3.12′), uses orbital coordinates for Levi tests with
central character. The following independence result concerns the regular
ordinary coordinates on the Hecke space in the central height domain.
The set of places is finite and contains the infinite places.

For a family of measured lifts `d` in components `c`, suppose that every
point satisfies `RegularModTorus` and that no point belongs to the central
translate of another indexed ordinary orbit. `RegularArgument.independent`
proves linear independence of the forms `heckeIntegral` for the prescribed
character and maximal compacts. Each lift may carry its own nonzero regular
right invariant quotient measure. There is no assumption of a basis or of
normalization across a stable class.

## Isolation of one coordinate

`RegularArgument.separate` treats a finite list and a distinguished index.
The other entries may repeat, provided their central orbits omit the
distinguished point. It constructs a Hecke test whose distinguished integral
has strictly positive real part and whose other integrals vanish.

1. `QuotientMeasure.openPos` chooses a point in the support of the nonzero
   measure. Transitivity of right translation and invariance then give
   positive mass on every nonempty open set.
2. `centralRange` is the range of the joint central and ordinary orbit
   map in the height domain. Its image after forgetting height is the
   specified orbit modulo the central torus. The closed embedding gives
   closedness of this range. It also gives `positive_neighbourhood` by
   excluding the image of the closed set of parameters where the real
   part of the character is nonpositive. The pair of identity parameters
   maps to the distinguished point and is its only preimage.
3. Inside this neighbourhood remove the finite union of the other closed
   ranges. Take a nonnegative smooth cutoff with compact support there
   and value one at the distinguished point. Average it against the
   character on the central torus using Haar measure. For the distinguished
   integral, `positive_average` applies Fubini to the continuous integrand
   on the central group times the centralizer quotient. The closed
   embedding makes its support compact. The real part is nonnegative
   everywhere and equals one at the identity parameters, so the integral
   has positive real part. On the other orbits `average_zero` applies
   because the integrand vanishes identically.
4. The average has the required equivariance, smoothness and compactness
   modulo the centre. `ArchCompact.interpolate_family` replaces it by a
   test of finite compact type preserving all integrals on the list.

Applying this construction to each term of a finite linear relation
forces each coefficient to be zero, also for an infinite index family.
