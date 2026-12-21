# Jacquet continuation on the full exponent space

AGIKMS v3 §1.8, p. 27, uses the holomorphic continuation of the Jacquet integral for each of the inducing data in Theorem 1.8.1. The Weyl image of a line in the source parameter space can miss the target's region of absolute convergence. `EntireJacquet` separates two properties of a single family indexed by all exponents.

* For some real bound, every smooth section has absolutely convergent Jacquet integral equal to the specified functional on the translated positive chamber.
* For each affine complex line, evaluation on every family with fixed restriction to the maximal compact subgroup is entire. This includes lines of zero slope.

This formulation asks only for scalar analyticity on lines. It is motivated also by Wallach, *Real Reductive Groups II*, §15.4.1, p. 381, which treats a cuspidal parabolic pair with discrete series inducing data and generic unitary character, using an opposite parabolic and a negative convergence chamber. Here the section and integral conventions are those of `ArchimedeanLine`. Existence, nonvanishing and an identification of Wallach's data with these conventions are outside this result.

`ParameterLine.weyl` uses linearity of pullback on the split part. `EntireJacquet.restrict` gives `Continues` whenever the line reaches the specified open chamber. For `unique`, choose a point deeper than both bounds and join an arbitrary exponent to it by an affine line. The two restrictions agree near parameter one by their integrals, so `Continues.unique` identifies their values at zero. `through` uses the same construction for one family. `continuous_of_one` and `continuous_of_finiteDimensional` then apply `ArchimedeanIntegralForms` along that line to prove continuity on smooth sections for unitary inducing data. The first assumes continuity of the inducing functional evaluated on sections at the identity. The second obtains it from finite dimensionality.
