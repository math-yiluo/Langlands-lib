# Uniqueness of normalized intertwining values

The normalization is the Rankin–Selberg quotient in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1. The Library defines a presentation by a
denominator-cleared relation to the unnormalized integral.

The integral determines at most one operator; this is the Library's
`IsIntertwiningIntegral.unique` (module `PresentationUniqueness`), and the value
uniqueness `IsNormalizedValue.unique` is in `NormalizedValueUniqueness`. This module
proves `IsNormalizedPresentation.value_eq`, the agreement of the regular values of two
normalized presentations, by the following route. For an inversion pair, the Langlands
L-polynomial and epsilon monomial are unique. Their finite products in the
normalization are entire functions of the parameters. Every L-polynomial has
constant coefficient one, so sufficiently large real parts of the inversion
differences make the normalizing numerator nonzero by the right half-plane
bound for spectral evaluation.

For two normalized presentations, use a convergence chamber common to both
unnormalized presentations and the nonvanishing bound. It is open and nonempty
because the inversion differences impose only strict inequalities with indices
in increasing order. Uniqueness of the weak integrals and cancellation of the
normalizing numerator give the cross-multiplied numerator identity there. Apply
`RationalFamily.smul_num_eq_of_isOpen` with the two regular denominators to get
the identity at every point. If the two denominators are nonzero at a point,
the identity equates the presented values.
