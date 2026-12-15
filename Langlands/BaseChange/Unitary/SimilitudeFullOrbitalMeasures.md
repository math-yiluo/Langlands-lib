# Reinstating the positive diagonal in orbital integrals

`SimilitudeFullOrbitalMeasures` relates two ways to integrate a complex function on the adelic group. The twist fixes the positive diagonal and restricts to the given twist on the norm-one subgroup. For a norm-one point, multiplication identifies the full twisted centralizer with the product of the positive diagonal and the norm-one twisted centralizer.

The full centralizer gets the pushforward of `similitudeDiagonalHaar k` times the given centralizer measure. There is a quotient measure compatible with this Haar measure and the ambient Haar measure. On that quotient the orbital integral of the diagonal average equals the norm-one orbital integral of `similitudeCentralAverage`, which uses the positive measure normalized by the ambient and norm-one Haar measures. The equality uses Lean's total integral for every function.

This is a consequence of the central product decomposition in `AdelicNormOneDecomposition` and the quotient transport in `FullFactorTwistedOrbital`. The scalar relating the two positive Haar measures transfers from the centralizer measure to the quotient measure by `IsCompatible.smul_eq_smul`. This accounts for using the same diagonal measure in the full centralizer and the full-group average.
