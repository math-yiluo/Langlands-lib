# Local additive integrals for the adelic block-swap formula

For a finite place \(v\), `localBlockSwapMeasure` gives additive Haar
measure on \(M_{t+1,r+1}(F_v)\) with \(M_{t+1,r+1}(\mathcal O_v)\) of
volume one. The latter is a compact open additive subgroup by the
finite product description of matrix entries.

`hasSum_localBlockSwapCosets` applies to an integrable complex kernel
invariant under translation by integral matrices. The quotient by the
integral matrices is countable. Integrating over the disjoint
measurable cosets gives a convergent sum. Each coset integral equals
the kernel value at its representative, by translation invariance and
the volume-one normalization.

`intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul_of_localIntegrals`
uses this sum in the adelic block-swap formula. It assumes that the
adelic integrand is integrable and factors upon inserting a matrix at
one finite place into an adelic matrix integral at that place. Each local
kernel must be integrable, invariant under integral-matrix translation,
and have integral equal to the local Rankin–Selberg ratio for the
supplied parameter. Under these hypotheses on the right half-plane,
the adelic integral is the partial Euler ratio times the integral over
the matrices integral outside the exceptional set. This is the
additive coset decomposition of the unramified factors in the block
intertwining integral of Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)*, §I.1, p. 607 and §II.1, pp. 643–644.
