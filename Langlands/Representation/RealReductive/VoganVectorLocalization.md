# Localization at an operator

`VectorLocalization T` is the vector space direct limit along the iterates
of a complex linear endomorphism `T`. It models the fractions with powers of
`T` as denominators, for use when inverting a Lie algebra action. The relation
`frac T (n+1) (T x) = frac T n x` gives a descent map from any compatible
family of maps. The operator induced by `T` is invertible, with inverse
increasing the denominator exponent by one.

The proof uses the direct limit of modules in Mathlib. Its zero criterion
says that a fraction representing zero has numerator killed by some power of
`T`. Thus each canonical map is injective if `T` is, and an intertwining
injection induces an injection between the two localizations even if the
operators have torsion.
