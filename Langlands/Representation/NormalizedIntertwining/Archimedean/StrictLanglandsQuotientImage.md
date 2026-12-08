# The Langlands quotient for strictly decreasing exponents

`StrictLanglandsQuotientImageStatement` takes the conclusion of Mœglin and
Waldspurger's §I.2 (1) for irreducible admissible discrete-series blocks and
restricts the real parts of the twisting parameters to be strictly decreasing.
For each additive character parameter and for both archimedean parameter
systems, the longest normalized operator is holomorphic at those parameters.
The kernel of each value is a proper \((\mathfrak g,K)\)-submodule containing
every proper \((\mathfrak g,K)\)-submodule of the source induction.
[Mœglin–Waldspurger (1989), §I.2 (1)](https://doi.org/10.24033/asens.1595)

`strictLanglandsQuotientImage` uses the real and complex closed-cone holomorphy
theorems for discrete series in `TemperedLengthAdditiveHolomorphy`. Strict
decrease makes every inversion gap of the reversal positive. Over \(\mathbb R\)
the proof applies `realDiscreteStrictNonvanishing`. Over \(\mathbb C\) it uses a
regular nonzero unnormalized value from
`complex_discreteStrictUnnormalizedNonvanishing` and transfers nonvanishing
through normalization using the strict-cone denominator theorem for tempered
parameters. The kernel is therefore proper. `reverseInducedKernel` supplies
the containment of every proper submodule.

The arithmetic progression of exponents of a single segment satisfies this
strict-order hypothesis.
