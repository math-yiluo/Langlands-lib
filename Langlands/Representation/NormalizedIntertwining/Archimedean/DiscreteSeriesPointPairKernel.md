# Kernels of irreducible images of decreasing discrete series inductions

`DiscreteSeriesStandardKernelFor` compares two intertwining maps out of a
common induction of irreducible admissible discrete series blocks with
weakly decreasing real exponents. Each map has irreducible image in the
sense of `HasIrreducibleImage`. The target inductions may be different, and
the kernels coincide as submodules of the source. The theorem
`discreteSeriesStandardKernel` proves the comparison over ℝ and ℂ.

This is a consequence of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*
(1989), §I.2 (1). In Lean, `langlandsQuotientImage` provides a regular value
of the longest normalized operator whose kernel is proper and contains every
proper `(𝔤, K)`-submodule. Each of the two kernels is proper by its
irreducible-image hypothesis and stable by `isGKSubmodule_ker`, so it is
contained in the longest operator's kernel. The second clause of
`HasIrreducibleImage` says that any proper stable submodule containing it
must equal it. Applying that clause to the longest operator's kernel for
both maps proves their equality.
