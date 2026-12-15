# The linear restricted contribution to the comparison of Hecke words

For a restricted linear test with infinite kernel $g$, finite factors $f$ and outside spherical level determined by $V$, `kpLinearRestrictedWordTrace` multiplies the selected trace `kpTraceLinearWordTrace` by `kpLinearNormalization`. The selection uses $d(S)=t$ for the index $S$ of a cuspidal summand. A word $l$ is a list of places outside $V$, standard Hecke indices and flags indicating whether to take the adjoint. Repetition is allowed.

`kpLinearRestrictedWordTrace_hasSum` expands this trace over all positive rank cuspidal classes $A$. The contribution of $A$ is `kpLinearRestrictedWeight` times the product of the letters evaluated at `kpLinearParameters` of $A$. Apply `kpTraceLinearWord_hasSum` to the restricted action using its trace class cuspidal compression and the outside fixed vectors in its image. Multiply the sum by the common normalization and extend by zero off `KPLinearSupport`.

For each standard scalar, `kpLinearRestrictedWeight_bound` uses the $L^1$ norm of the standard Hecke function as a uniform bound on the support. Indeed `KPLinearSupport.unitary` gives the character estimate there.

`KPSphericalCuspidalFamily.CoverWordSpectrum.compare_restricted` combines this expansion with a given covering word spectrum. It requires a signed family of proper isobaric terms with bounded standard scalars on its support and, for every word, a convergent expansion of the normalized linear trace minus the covering trace by those terms. The two remaining linear parameter conditions in `CoverWordSpectrum.compare` follow from `kpLinearParameters_prescribed` and `KPLinearSupport.isobaric`. The result is conditional on the signed expansion of the difference.
